import Target
import TwoTorsion
import Mathlib.GroupTheory.FiniteAbelian.Basic

namespace SelfCentralizingKleinFour

open Subgroup

variable {G : Type*} [Group G]

theorem locally_finite_of_commutative_periodic {N : Type*} [CommGroup N]
    (periodic : ∀ x : N, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) :
    locallyFiniteGroup N := by
  intro S hS
  let : Finite S := hS
  let : Group.FG (closure S) := Group.closure_finite_fg S
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  obtain ⟨n, hn, vanish⟩ := periodic x.val
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext vanish⟩

theorem orders_odd_of_trivial_finite_normal_subgroups
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (four : Nat.card H = 4) (notCyclic : ¬ IsCyclic H)
    (selfCentralizing : centralizer (H : Set G) = H)
    (noFiniteNormal : ∀ K : Subgroup G, K.Normal → Finite K → K = ⊥)
    (periodic : ∀ x : G, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) :
    ∀ x : N, Odd (orderOf x) := by
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  let T := (powMonoidHom (α := N) 2).ker
  have finiteT : Finite T :=
    (two_torsion_bound_of_frozen_hypotheses H N four notCyclic selfCentralizing).1
  let K := T.map N.subtype
  let toK (x : T) : K := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  have finiteK : Finite K := Finite.of_surjective toK (by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  have normalK : K.Normal := by
    constructor
    intro y hy g
    obtain ⟨x, hx, rfl⟩ := hy
    let z := (MulAut.conjNormal (H := N) g) x
    have hz : z ^ 2 = 1 := by
      change ((MulAut.conjNormal (H := N) g) x) ^ 2 = 1
      rw [← map_pow, show x ^ 2 = 1 from hx, map_one]
    exact ⟨z,hz,rfl⟩
  have bottom := noFiniteNormal K normalK finiteK
  have noSquare (x : N) (square : x ^ 2 = 1) : x = 1 := by
    have mem : x.val ∈ K := ⟨x, square, rfl⟩
    rw [bottom] at mem
    exact Subtype.ext (Subgroup.mem_bot.mp mem)
  intro x
  obtain ⟨n, hn, vanish⟩ := periodic x.val
  have finiteOrder : IsOfFinOrder x :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext vanish⟩
  by_contra notOdd
  obtain ⟨k, twice⟩ := Nat.not_odd_iff_even.mp notOdd
  have square : (x ^ k) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_two, ← twice, pow_orderOf_eq_one]
  have divides := orderOf_dvd_of_pow_eq_one (noSquare (x ^ k) square)
  have pos := finiteOrder.orderOf_pos
  have kPos : 0 < k := by omega
  have le := Nat.le_of_dvd kPos divides
  omega

theorem abelian_normal_is_trivial_of_reduced_hypotheses
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (four : Nat.card H = 4) (notCyclic : ¬ IsCyclic H)
    (selfCentralizing : centralizer (H : Set G) = H)
    (noFiniteNormal : ∀ K : Subgroup G, K.Normal → Finite K → K = ⊥)
    (noLocallyFiniteOdd : ∀ K : Subgroup G, K.Normal → locallyFiniteGroup K →
      (∀ x : K, Odd (orderOf x)) → K = ⊥)
    (periodic : ∀ x : G, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) :
    N = ⊥ := by
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  have localN : locallyFiniteGroup N := locally_finite_of_commutative_periodic fun x => by
    obtain ⟨n, hn, vanish⟩ := periodic x.val
    exact ⟨n, hn, Subtype.ext vanish⟩
  exact noLocallyFiniteOdd N inferInstance localN
    (orders_odd_of_trivial_finite_normal_subgroups H N four notCyclic selfCentralizing
      noFiniteNormal periodic)

end SelfCentralizingKleinFour

#print axioms SelfCentralizingKleinFour.abelian_normal_is_trivial_of_reduced_hypotheses
