import Target
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Sylow

namespace KleinFour

theorem finite_of_fg_of_locally_finite_kernel
    {G Q : Type*} [Group G] [Group Q] [Group.FG G]
    (f : G →* Q) [Finite f.range] (hker : locallyFiniteGroup f.ker) :
    Finite G := by
  have : Finite (G ⧸ f.ker) := Finite.of_injective
    (QuotientGroup.quotientKerEquivRange f) (QuotientGroup.quotientKerEquivRange f).injective
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨S, hS, finiteS⟩ := Group.fg_iff.mp (inferInstance : Group.FG f.ker)
  have finiteTop := hker S finiteS
  rw [hS] at finiteTop
  have finiteKer : Finite f.ker := Finite.of_injective
    (Subgroup.topEquiv (G := f.ker)).symm (Subgroup.topEquiv (G := f.ker)).symm.injective
  exact f.finite_iff_finite_ker_range.mpr ⟨finiteKer, inferInstance⟩

private theorem locallyFinite_of_embedding
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (inj : Function.Injective f)
    (hQ : locallyFiniteGroup Q) : locallyFiniteGroup G := by
  intro S finiteS
  have finiteImage := hQ (f '' S) (finiteS.image f)
  rw [← MonoidHom.map_closure] at finiteImage
  let inclusion (x : Subgroup.closure S) : (Subgroup.closure S).map f :=
    ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
  exact Finite.of_injective inclusion (fun x y h =>
    Subtype.ext (inj (congrArg (fun z : (Subgroup.closure S).map f => z.val) h)))

theorem locally_finite_of_kernel_and_target
    {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hker : locallyFiniteGroup f.ker) (hQ : locallyFiniteGroup Q) :
    locallyFiniteGroup G := by
  intro S finiteS
  let J := Subgroup.closure S
  let g := f.comp J.subtype
  have : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr
    ((Subgroup.fg_iff J).mpr ⟨S, rfl, finiteS⟩)
  have image : g.range = J.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have : Finite g.range := by
    rw [image, show J = Subgroup.closure S from rfl, MonoidHom.map_closure]
    exact hQ (f '' S) (finiteS.image f)
  let inclusion : g.ker →* f.ker :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective inclusion := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : f.ker => z.val) eq
  exact finite_of_fg_of_locally_finite_kernel g
    (locallyFinite_of_embedding inclusion inj hker)

#print axioms locally_finite_of_kernel_and_target

private theorem injective_on_order_four
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (odd : ∀ x : f.ker, Odd (orderOf x)) (H : Subgroup G) (cardH : Nat.card H = 4) :
    Function.Injective (f.comp H.subtype) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x h
  have hx : f x.val = 1 := h
  have ho : Odd (orderOf x) := by
    let y : f.ker := ⟨x.val, hx⟩
    have orderEq : orderOf x = orderOf y := calc
      orderOf x = orderOf (x.val : G) := (orderOf_injective H.subtype H.subtype_injective x).symm
      _ = orderOf y := orderOf_injective f.ker.subtype f.ker.subtype_injective y
    rw [orderEq]
    exact odd y
  have div : orderOf x ∣ 4 := cardH ▸ orderOf_dvd_natCard x
  have cop : Nat.Coprime 4 (orderOf x) := ho.coprime_two_left.pow_left 2
  exact Subgroup.mem_bot.mpr
    (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop div (dvd_refl _)))

private noncomputable def imageEquiv
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (H : Subgroup G)
    (inj : Function.Injective (f.comp H.subtype)) : H ≃* H.map f :=
  MulEquiv.ofBijective (f.subgroupMap H)
    ⟨fun _ _ h => inj (congrArg Subtype.val h), f.subgroupMap_surjective H⟩

theorem centralizer_image_eq_of_locally_finite_odd_kernel
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (onto : Function.Surjective f)
    (hker : locallyFiniteGroup f.ker) (odd : ∀ x : f.ker, Odd (orderOf x))
    (H : Subgroup G) (cardH : Nat.card H = 4)
    (self : Subgroup.centralizer (H : Set G) = H) :
    Subgroup.centralizer ((H.map f : Subgroup Q) : Set Q) = H.map f := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have finiteH : Finite H := Nat.finite_of_card_ne_zero (by simp [cardH])
  have inj := injective_on_order_four f odd H cardH
  have mapCard : Nat.card (H.map f) = 4 :=
    (Nat.card_congr (imageEquiv f H inj).toEquiv).symm.trans cardH
  have imageComm {x y : Q} (hx : x ∈ H.map f) (hy : y ∈ H.map f) : Commute x y := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have cb : b ∈ Subgroup.centralizer (H : Set G) := self.symm ▸ hb
    have commute : Commute a b := (Subgroup.mem_centralizer_iff.mp cb) a ha
    exact commute.map f
  apply le_antisymm
  · intro q hq
    obtain ⟨g, rfl⟩ := onto q
    have qComm {a : G} (ha : a ∈ H) : Commute (f g) (f a) :=
      ((Subgroup.mem_centralizer_iff.mp hq) (f a) ⟨a, ha, rfl⟩ :
        Commute (f a) (f g)).symm
    let K := H.map (MulAut.conj g).toMonoidHom
    have Kcard : Nat.card K = 4 :=
      (Nat.card_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).toEquiv).symm.trans cardH
    have Kmap : K.map f = H.map f := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, by simp [MulAut.conj_apply, (qComm ha).mul_inv_cancel]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨MulAut.conj g a, ⟨a, ha, rfl⟩,
          by simp [MulAut.conj_apply, (qComm ha).mul_inv_cancel]⟩
    let J := H ⊔ K
    let F := f.comp J.subtype
    have hHJ : H ≤ J := le_sup_left
    have hKJ : K ≤ J := le_sup_right
    have : Finite K := Nat.finite_of_card_ne_zero (by simp [Kcard])
    have fgH : H.FG := (Group.fg_iff_subgroup_fg H).mp Monoid.fg_of_finite
    have fgK : K.FG := (Group.fg_iff_subgroup_fg K).mp Monoid.fg_of_finite
    have : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr (fgH.sup fgK)
    have FRange : F.range = H.map f := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
      change (H ⊔ K).map f = _
      rw [Subgroup.map_sup, Kmap, sup_idem]
    have : Finite F.range := Nat.finite_of_card_ne_zero (by rw [FRange, mapCard]; decide)
    let kerInclusion : F.ker →* f.ker :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have kerInj : Function.Injective kerInclusion := fun x y eq =>
      Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) eq))
    have : Finite J := finite_of_fg_of_locally_finite_kernel F
      (locallyFinite_of_embedding kerInclusion kerInj hker)
    have kerOdd : ¬ 2 ∣ Nat.card F.ker := by
      intro dvd
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 dvd
      have ho := odd (kerInclusion x)
      rw [orderOf_injective kerInclusion kerInj, hx] at ho
      exact (by decide : ¬ Odd (2 : ℕ)) ho
    have Jcard : Nat.card J = 4 * Nat.card F.ker := by
      rw [← Subgroup.card_ker_mul_card_range F, FRange, mapCard, Nat.mul_comm]
    have makeSylow (L : Subgroup J) (hL : Nat.card L = 4) :
        ∃ P : Sylow 2 J, (P : Subgroup J) = L := by
      have hP : IsPGroup 2 L := IsPGroup.of_card (n := 2) hL
      have index : L.index = Nat.card F.ker := by
        have count := Subgroup.card_mul_index L
        rw [hL, Jcard] at count
        omega
      exact ⟨hP.toSylow (index ▸ kerOdd), rfl⟩
    obtain ⟨P, hP⟩ := makeSylow (H.subgroupOf J)
      ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHJ).toEquiv).trans cardH)
    obtain ⟨R, hR⟩ := makeSylow (K.subgroupOf J)
      ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKJ).toEquiv).trans Kcard)
    obtain ⟨z, hz⟩ := MulAction.exists_smul_eq J P R
    have qz : f z.val ∈ H.map f := by
      rw [← FRange]
      exact ⟨z, rfl⟩
    have normalized (a : G) (ha : a ∈ H) :
        z.val⁻¹ * g * a * (z.val⁻¹ * g)⁻¹ ∈ H := by
      let b : J := ⟨MulAut.conj g a, hKJ ⟨a, ha, rfl⟩⟩
      have hb : b ∈ (R : Subgroup J) := by
        rw [hR]
        exact ⟨a, ha, rfl⟩
      have hconj : (MulAut.conj z)⁻¹ b ∈ (P : Subgroup J) := by
        have he := congrArg (fun T : Sylow 2 J => (T : Subgroup J)) hz
        rw [Sylow.coe_subgroup_smul] at he
        rw [← he, Subgroup.pointwise_smul_def] at hb
        obtain ⟨x, hx, eq⟩ := hb
        have eq' : MulAut.conj z x = b := eq
        rw [← eq']
        change (MulAut.conj z).symm ((MulAut.conj z) x) ∈ (P : Subgroup J)
        rwa [MulEquiv.symm_apply_apply]
      rw [hP, Subgroup.mem_subgroupOf] at hconj
      simpa [b, MulAut.conj_apply, MulAut.conj_symm_apply, mul_assoc] using hconj
    have ctr : z.val⁻¹ * g ∈ Subgroup.centralizer (H : Set G) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      have hi := normalized a ha
      have qComm' : Commute (f (z.val⁻¹ * g)) (f a) := by
        rw [map_mul, map_inv]
        exact (imageComm qz ⟨a, ha, rfl⟩).inv_left.mul_left (qComm ha)
      have eq : (z.val⁻¹ * g) * a * (z.val⁻¹ * g)⁻¹ = a := by
        have equal : (f.comp H.subtype) ⟨_, hi⟩ = (f.comp H.subtype) ⟨_, ha⟩ := by
          change f ((z.val⁻¹ * g) * a * (z.val⁻¹ * g)⁻¹) = f a
          rw [map_mul, map_mul, map_inv, qComm'.mul_inv_cancel]
        exact congrArg Subtype.val (inj equal)
      exact (mul_inv_eq_iff_eq_mul.mp eq).symm
    rw [self] at ctr
    have fctr : f (z.val⁻¹ * g) ∈ H.map f := ⟨_, ctr, rfl⟩
    have joined := (H.map f).mul_mem qz fctr
    simpa using joined
  · intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    exact fun _ hy => imageComm hy hx

#print axioms centralizer_image_eq_of_locally_finite_odd_kernel

theorem counterexample_descends_through_locally_finite_odd_kernel
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (onto : Function.Surjective f)
    (hker : locallyFiniteGroup f.ker) (odd : ∀ x : f.ker, Odd (orderOf x))
    (periodic : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1)
    (H : Subgroup G) (cardH : Nat.card H = 4) (notCyclic : ¬ IsCyclic H)
    (self : Subgroup.centralizer (H : Set G) = H) (notLocal : ¬ locallyFiniteGroup G) :
    (∀ q : Q, ∃ n : ℕ, 0 < n ∧ q ^ n = 1) ∧
      (∃ K : Subgroup Q, Nat.card K = 4 ∧ ¬ IsCyclic K ∧
        Subgroup.centralizer (K : Set Q) = K) ∧ ¬ locallyFiniteGroup Q := by
  let e := imageEquiv f H (injective_on_order_four f odd H cardH)
  refine ⟨?_, ⟨H.map f, (Nat.card_congr e.toEquiv).symm.trans cardH, ?_,
    centralizer_image_eq_of_locally_finite_odd_kernel f onto hker odd H cardH self⟩,
    fun localQ => notLocal (locally_finite_of_kernel_and_target f hker localQ)⟩
  · intro q
    obtain ⟨g, rfl⟩ := onto q
    obtain ⟨n, hn, eq⟩ := periodic g
    exact ⟨n, hn, by rw [← map_pow, eq, map_one]⟩
  · intro cyclic
    exact notCyclic (isCyclic_of_surjective e.symm e.symm.surjective)

#print axioms counterexample_descends_through_locally_finite_odd_kernel

end KleinFour
