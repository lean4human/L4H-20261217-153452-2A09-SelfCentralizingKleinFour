-- From auricautolive-cell, CC BY 4.0. See README.md.
import Mathlib.GroupTheory.Index

namespace SelfCentralizingKleinFour

open Subgroup

variable {A : Type*} [CommGroup A]

def displacement (σ : A →* A) : A →* A where
  toFun a := σ a * a⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm, mul_left_comm, mul_assoc]

theorem mem_ker_displacement (σ : A →* A) (a : A) :
    a ∈ (displacement σ).ker ↔ σ a = a := by
  change σ a * a⁻¹ = 1 ↔ σ a = a
  exact mul_inv_eq_one

/-- An involution acting on an elementary abelian 2-group has image of its
displacement map contained in the fixed subgroup. -/
private theorem displacement_range_le_ker (σ : A →* A)
    (involutive : Function.Involutive σ) (powers : ∀ a : A, a ^ 2 = 1) :
    (displacement σ).range ≤ (displacement σ).ker := by
  intro a ha
  obtain ⟨b, rfl⟩ := ha
  have selfInverse (x : A) : x⁻¹ = x := by
    have h := powers x
    rw [pow_two] at h
    exact inv_eq_of_mul_eq_one_right h
  apply (mem_ker_displacement σ _).mpr
  change σ (σ b * b⁻¹) = σ b * b⁻¹
  rw [map_mul, map_inv, involutive b, selfInverse b, selfInverse (σ b), mul_comm]

/-- If the fixed subgroup is finite, the whole group is finite and its
cardinality is at most the square of the fixed subgroup's cardinality. -/
theorem card_le_fixed_sq (σ : A →* A)
    (involutive : Function.Involutive σ) (powers : ∀ a : A, a ^ 2 = 1)
    (finiteFixed : Finite (displacement σ).ker) :
    Finite A ∧ Nat.card A ≤ (Nat.card (displacement σ).ker) ^ 2 := by
  let δ := displacement σ
  let : Finite δ.ker := finiteFixed
  let j : δ.range → δ.ker :=
    fun x => ⟨x.val, displacement_range_le_ker σ involutive powers x.property⟩
  have inj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun x : δ.ker => x.val) h)
  let : Finite δ.range := Finite.of_injective j inj
  have cardEq := Subgroup.card_ker_mul_card_range δ
  have cardPos : 0 < Nat.card A :=
    cardEq ▸ Nat.mul_pos (Nat.card_pos (α := δ.ker)) (Nat.card_pos (α := δ.range))
  refine ⟨(Nat.card_pos_iff.mp cardPos).2, ?_⟩
  change Nat.card A ≤ Nat.card δ.ker ^ 2
  rw [← cardEq, pow_two]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective j inj)


/-- Two commuting involutions give the fourth-power bound in terms of their
common fixed subgroup. -/
theorem card_le_common_fixed_fourth (σ τ : A →* A)
    (σInv : Function.Involutive σ) (τInv : Function.Involutive τ)
    (commute : Function.Commute σ τ) (powers : ∀ a : A, a ^ 2 = 1)
    (finiteCommon : Finite ((displacement σ).ker ⊓ (displacement τ).ker : Subgroup A)) :
    Finite A ∧
      Nat.card A ≤ Nat.card ((displacement σ).ker ⊓ (displacement τ).ker : Subgroup A) ^ 4 := by
  let K := (displacement σ).ker
  let common : Subgroup A := K ⊓ (displacement τ).ker
  let restricted : K →* K := (τ.comp K.subtype).codRestrict K fun x => by
    apply (mem_ker_displacement σ _).mpr
    change σ (τ x.val) = τ x.val
    rw [commute x.val, (mem_ker_displacement σ x.val).mp x.property]
  have invRestricted : Function.Involutive restricted :=
    fun x => Subtype.ext (τInv x.val)
  have powersRestricted (x : K) : x ^ 2 = 1 := Subtype.ext (powers x.val)
  let D := (displacement restricted).ker
  have fixed (x : K) : x ∈ D ↔ (x : A) ∈ (displacement τ).ker := by
    rw [mem_ker_displacement, mem_ker_displacement]
    exact ⟨fun h => congrArg (fun y : K => y.val) h, fun h => Subtype.ext h⟩
  let e : D ≃ common := {
    toFun x := ⟨x.val.val, x.val.property, (fixed x.val).mp x.property⟩
    invFun x := ⟨⟨x.val, x.property.1⟩, (fixed ⟨x.val, x.property.1⟩).mpr x.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let : Finite common := finiteCommon
  have finiteD : Finite D := Finite.of_injective e e.injective
  obtain ⟨finiteK, cardK⟩ := card_le_fixed_sq restricted invRestricted powersRestricted finiteD
  obtain ⟨finiteA, cardA⟩ := card_le_fixed_sq σ σInv powers finiteK
  refine ⟨finiteA, cardA.trans ?_⟩
  change Nat.card K ^ 2 ≤ Nat.card common ^ 4
  have sameCard := Nat.card_congr e
  have sq := Nat.pow_le_pow_left cardK 2
  change Nat.card K ^ 2 ≤ (Nat.card D ^ 2) ^ 2 at sq
  rw [sameCard, ← pow_mul] at sq
  exact sq

end SelfCentralizingKleinFour

#print axioms SelfCentralizingKleinFour.card_le_fixed_sq
#print axioms SelfCentralizingKleinFour.card_le_common_fixed_fourth
