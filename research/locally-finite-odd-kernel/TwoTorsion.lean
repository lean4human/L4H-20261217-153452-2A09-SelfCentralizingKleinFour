-- From auricautolive-cell, CC BY 4.0. See README.md.
import ElementaryTwoTorsion
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace SelfCentralizingKleinFour

open Subgroup

variable {G : Type*} [Group G]

/-- In a group with a self-centralizing Klein four, the elements of an
abelian normal subgroup whose square is one form a group of order at most four. -/
theorem finite_two_torsion_of_abelian_normal (H N : Subgroup G) [IsKleinFour H]
    [N.Normal] [IsMulCommutative N] (selfCentralizing : centralizer (H : Set G) = H) :
    Finite {x : N // x ^ 2 = 1} ∧ Nat.card {x : N // x ^ 2 = 1} ≤ 4 := by
  classical
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  let T := (powMonoidHom (α := N) 2).ker
  change Finite T ∧ Nat.card T ≤ 4
  let conj : G →* MulAut N := MulAut.conjNormal
  let restrict (a : G) : T →* T :=
    (conj a).toMonoidHom.comp T.subtype |>.codRestrict T (fun x => by
      change (conj a x.val) ^ 2 = 1
      rw [← map_pow, show x.val ^ 2 = 1 from x.property, map_one])
  have invRestrict (a : H) : Function.Involutive (restrict a.val) := by
    intro x
    apply Subtype.ext
    change conj a.val (conj a.val x.val) = x.val
    have aa : a.val * a.val = (1 : G) :=
      congrArg (fun a : H => a.val) (IsKleinFour.mul_self a)
    have h := congrArg (fun f : MulAut N => f x.val) ((conj.map_mul a.val a.val).symm)
    rw [aa, map_one] at h
    exact h
  have commuteRestrict (a b : H) : Function.Commute (restrict a.val) (restrict b.val) := by
    intro x
    apply Subtype.ext
    change conj a.val (conj b.val x.val) = conj b.val (conj a.val x.val)
    let : IsMulCommutative H := IsKleinFour.isMulCommutative
    have ab : a.val * b.val = b.val * a.val :=
      congrArg (fun a : H => a.val) (mul_comm' a b)
    have h := congrArg (fun f : MulAut N => f x.val) (congrArg conj ab)
    simp only [map_mul] at h
    exact h
  have squareT (x : T) : x ^ 2 = 1 := Subtype.ext x.property
  let : Finite H := Nat.finite_of_card_ne_zero (by simp)
  let : Fintype H := Fintype.ofFinite H
  have allFour {a b : H} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
      (x : T) (fixA : restrict a.val x = x) (fixB : restrict b.val x = x) :
      (x.val : G) ∈ H := by
    have aComm : a.val * x.val.val = x.val.val * a.val := by
      have e := congrArg (fun t : T => t.val.val) fixA
      change a.val * x.val.val * a.val⁻¹ = x.val.val at e
      exact mul_inv_eq_iff_eq_mul.mp e
    have bComm : b.val * x.val.val = x.val.val * b.val := by
      have e := congrArg (fun t : T => t.val.val) fixB
      change b.val * x.val.val * b.val⁻¹ = x.val.val at e
      exact mul_inv_eq_iff_eq_mul.mp e
    rw [← selfCentralizing]
    apply mem_centralizer_iff.mpr
    intro g hg
    let u : H := ⟨g, hg⟩
    have casesU : u ∈ ({a * b, a, b, (1 : H)} : Finset H) :=
      IsKleinFour.eq_finset_univ ha hb hab ▸ Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at casesU
    change u.val * x.val.val = x.val.val * u.val
    rcases casesU with h | h | h | h
    · exact h ▸ (show Commute a.val x.val.val from aComm).mul_left
        (show Commute b.val x.val.val from bComm)
    · exact h ▸ aComm
    · exact h ▸ bComm
    · rw [h]
      exact (Commute.one_left _).eq
  have existsB (a : H) (ha : a ≠ 1) : ∃ b : H, b ≠ 1 ∧ a ≠ b := by
    by_contra! h
    have all : Finset.univ = ({1, a} : Finset H) := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hb : b = 1
      · exact Or.inl hb
      · exact Or.inr (h b hb).symm
    have counts := congrArg Finset.card all
    rw [Finset.card_univ, IsKleinFour.card_four'] at counts
    simp [ha.symm] at counts
  by_cases contained : H ≤ N
  · have inH (x : N) : x.val ∈ H := by
      rw [← selfCentralizing]
      exact mem_centralizer_iff.mpr fun h hh =>
        congrArg (fun n : N => n.val) (mul_comm' (⟨h, contained hh⟩ : N) x)
    let j : T → H := fun x => ⟨x.val.val, inH x.val⟩
    have inj : Function.Injective j := fun _ _ eq =>
      Subtype.ext (Subtype.ext (congrArg (fun h : H => h.val) eq))
    exact ⟨Finite.of_injective j inj, IsKleinFour.card_four (G := H) ▸ Nat.card_le_card_of_injective j inj⟩
  · by_cases disjoint : ∀ a : H, a.val ∈ N → a = 1
    · have nt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by simp)
      obtain ⟨a, ha⟩ := exists_ne (1 : H)
      obtain ⟨b, hb, hab⟩ := existsB a ha
      let σ := restrict a.val
      let τ := restrict b.val
      let C := (displacement σ).ker ⊓ (displacement τ).ker
      let : Subsingleton C := by
        refine ⟨fun x y => ?_⟩
        have identity (x : C) : x = 1 := by
          have h := allFour ha hb hab x.val
            ((mem_ker_displacement σ _).mp x.property.1)
            ((mem_ker_displacement τ _).mp x.property.2)
          have e := disjoint ⟨x.val.val.val, h⟩ x.val.val.property
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun h : H => h.val) e
        exact (identity x).trans (identity y).symm
      obtain ⟨fin, card⟩ := card_le_common_fixed_fourth σ τ (invRestrict a) (invRestrict b)
        (commuteRestrict a b) squareT (inferInstance : Finite C)
      change Nat.card T ≤ Nat.card C ^ 4 at card
      have cardC : Nat.card C = 1 := Nat.card_unique (α := C)
      have bound : Nat.card C ^ 4 ≤ 4 := by rw [cardC]; decide
      exact ⟨fin, card.trans bound⟩
    · push Not at disjoint
      obtain ⟨a, aN, ha⟩ := disjoint
      obtain ⟨b, hb, hab⟩ := existsB a ha
      let τ := restrict b.val
      let C := (displacement τ).ker
      have aFix (x : T) : restrict a.val x = x := by
        apply Subtype.ext
        apply Subtype.ext
        change a.val * x.val.val * a.val⁻¹ = x.val.val
        have commute : a.val * x.val.val = x.val.val * a.val :=
          congrArg (fun n : N => n.val) (mul_comm' (⟨a.val, aN⟩ : N) x.val)
        rw [commute, mul_assoc, mul_inv_cancel, mul_one]
      let J : Subgroup H := N.comap H.subtype
      let j : C → J := fun x =>
        ⟨⟨x.val.val.val, allFour ha hb hab x.val (aFix x.val)
          ((mem_ker_displacement τ _).mp x.property)⟩, x.val.val.property⟩
      have inj : Function.Injective j := fun _ _ eq =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun h : J => h.val.val) eq)))
      have proper : J ≠ ⊤ := by
        intro top
        exact contained fun h hh => show ⟨h, hh⟩ ∈ J from top ▸ mem_top _
      have cdvd : Nat.card J ∣ 4 := IsKleinFour.card_four (G := H) ▸ J.card_subgroup_dvd_card
      have lt : Nat.card J < 4 := by
        simpa only [Subgroup.card_top, IsKleinFour.card_four] using
          (card_lt_of_lt (lt_top_iff_ne_top.mpr proper) : Nat.card J < Nat.card (⊤ : Subgroup H))
      have small : Nat.card J ≤ 2 := by
        by_contra! greater
        have three : Nat.card J = 3 := by omega
        rw [three] at cdvd
        norm_num at cdvd
      obtain ⟨fin, card⟩ := card_le_fixed_sq τ (invRestrict b) squareT (Finite.of_injective j inj)
      exact ⟨fin, card.trans (Nat.pow_le_pow_left ((Nat.card_le_card_of_injective j inj).trans small) 2)⟩


/-- The bound under the cardinality, noncyclicity and centralizer hypotheses
in the frozen proposition. -/
theorem two_torsion_bound_of_frozen_hypotheses (H N : Subgroup G)
    [N.Normal] [IsMulCommutative N] (four : Nat.card H = 4) (noncyclic : ¬ IsCyclic H)
    (selfCentralizing : centralizer (H : Set G) = H) :
    Finite {x : N // x ^ 2 = 1} ∧ Nat.card {x : N // x ^ 2 = 1} ≤ 4 := by
  let : Finite H := Nat.finite_of_card_ne_zero (by rw [four]; decide)
  have orderDvd (x : H) : orderOf x ∣ 2 := by
    have dvd := orderOf_dvd_natCard x
    rw [four] at dvd
    have notFour : orderOf x ≠ 4 :=
      fun eq => noncyclic (isCyclic_of_orderOf_eq_card x (eq.trans four.symm))
    have leFour : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) dvd
    interval_cases h : orderOf x <;> simp_all
  have square (x : H) : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (orderDvd x)
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [four]; decide)
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have order : orderOf x = 2 := orderOf_eq_prime (square x) hx
  have lower := Monoid.order_dvd_exponent x
  rw [order] at lower
  let : IsKleinFour H :=
    ⟨four, Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one square) lower⟩
  exact finite_two_torsion_of_abelian_normal H N selfCentralizing

end SelfCentralizingKleinFour

#print axioms SelfCentralizingKleinFour.finite_two_torsion_of_abelian_normal
#print axioms SelfCentralizingKleinFour.two_torsion_bound_of_frozen_hypotheses
