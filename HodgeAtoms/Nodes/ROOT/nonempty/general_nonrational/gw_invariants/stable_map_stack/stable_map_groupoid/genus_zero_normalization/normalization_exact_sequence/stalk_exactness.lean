module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.stalk_exactness_node_bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child6.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.two_primes_over
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

namespace HodgeAtoms

noncomputable section

universe u

/-- If `B` is an integral `A`-algebra with an injective structure map, a common denominator
`c ∈ A` that is a nonzerodivisor on `B`, and such that every localization of `B` at a maximal
ideal is an integrally closed domain, then `B` is canonically `A`-algebra isomorphic to
`integralClosure A (FractionRing A)`. -/
private theorem exists_algEquiv_integralClosure_of_conductor
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (hinj : Function.Injective (algebraMap A B))
    (c : A) (hc : algebraMap A B c ∈ nonZeroDivisors B)
    (hcB : ∀ b : B, ∃ a : A, algebraMap A B c * b = algebraMap A B a)
    (hloc : ∀ (M : Ideal B) [M.IsMaximal],
      IsDomain (Localization.AtPrime M) ∧ IsIntegrallyClosed (Localization.AtPrime M)) :
    Nonempty (B ≃ₐ[A] ↥(integralClosure A (FractionRing A))) := by
  classical
  have hcA : c ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    apply hinj
    rw [map_zero]
    exact mem_nonZeroDivisors_iff_left.mp hc _ (by rw [← map_mul, mul_comm, ha, map_zero])
  have hnzd : ∀ s ∈ nonZeroDivisors A, algebraMap A B s ∈ nonZeroDivisors B := by
    intro s hs
    rw [mem_nonZeroDivisors_iff_left]
    intro b hb
    obtain ⟨a, ha⟩ := hcB b
    have hmul : algebraMap A B (a * s) = 0 := by
      rw [map_mul, ← ha, mul_assoc, mul_comm b, hb, mul_zero]
    have has : a * s = 0 := hinj (by rw [hmul, map_zero])
    have ha0 : a = 0 := mem_nonZeroDivisors_iff_right.mp hs a has
    rw [ha0, map_zero] at ha
    exact mem_nonZeroDivisors_iff_right.mp hc b (by rw [mul_comm]; exact ha)
  have hcUnit : IsUnit (algebraMap A (FractionRing A) c) :=
    IsLocalization.map_units (FractionRing A) ⟨c, hcA⟩
  choose num hnum using hcB
  let jFun : B → FractionRing A := fun b =>
    IsLocalization.mk' (FractionRing A) (num b) ⟨c, hcA⟩
  have hj_spec : ∀ b a, algebraMap A B c * b = algebraMap A B a →
      algebraMap A (FractionRing A) c * jFun b = algebraMap A (FractionRing A) a := by
    intro b a ha
    have hEq : num b = a := hinj ((hnum b).symm.trans ha)
    rw [← hEq, mul_comm]
    exact IsLocalization.mk'_spec (FractionRing A) (num b) ⟨c, hcA⟩
  have hj_mul_c : ∀ b, algebraMap A (FractionRing A) c * jFun b =
      algebraMap A (FractionRing A) (num b) := fun b => hj_spec b (num b) (hnum b)
  let j : B →ₐ[A] FractionRing A :=
    { toFun := jFun
      map_one' := hcUnit.mul_left_cancel (by
        rw [hj_spec 1 c (by rw [mul_one]), mul_one])
      map_mul' := fun b₁ b₂ => by
        apply hcUnit.mul_left_cancel
        apply hcUnit.mul_left_cancel
        have h12 : algebraMap A B c * (algebraMap A B c * (b₁ * b₂)) =
            algebraMap A B (num b₁ * num b₂) := by
          rw [map_mul, ← hnum b₁, ← hnum b₂]; ring
        have h12' : algebraMap A (FractionRing A) c * jFun (b₁ * b₂) =
            algebraMap A (FractionRing A) (num (b₁ * b₂)) := hj_mul_c (b₁ * b₂)
        have hnum_eq : c * num (b₁ * b₂) = num b₁ * num b₂ := hinj (by
          rw [map_mul, ← hnum (b₁ * b₂)]; exact h12)
        calc
          algebraMap A (FractionRing A) c * (algebraMap A (FractionRing A) c * jFun (b₁ * b₂))
              = algebraMap A (FractionRing A) (c * num (b₁ * b₂)) := by rw [map_mul, ← h12']
          _ = algebraMap A (FractionRing A) (num b₁ * num b₂) := by rw [hnum_eq]
          _ = (algebraMap A (FractionRing A) c * jFun b₁) *
                (algebraMap A (FractionRing A) c * jFun b₂) := by
              rw [map_mul, hj_mul_c b₁, hj_mul_c b₂]
          _ = algebraMap A (FractionRing A) c *
                (algebraMap A (FractionRing A) c * (jFun b₁ * jFun b₂)) := by ring
      map_zero' := hcUnit.mul_left_cancel (by
        rw [hj_spec 0 0 (by rw [mul_zero, map_zero]), mul_zero, map_zero])
      map_add' := fun b₁ b₂ => hcUnit.mul_left_cancel (by
        rw [mul_add, hj_mul_c b₁, hj_mul_c b₂, ← map_add]
        exact hj_spec (b₁ + b₂) (num b₁ + num b₂) (by rw [mul_add, map_add, hnum b₁, hnum b₂]))
      commutes' := fun a => hcUnit.mul_left_cancel (by
        rw [← map_mul]
        exact hj_spec (algebraMap A B a) (c * a) (by rw [map_mul])) }
  have hj_inj : Function.Injective j := by
    intro b₁ b₂ h
    have h1 : algebraMap A (FractionRing A) (num b₁) = algebraMap A (FractionRing A) (num b₂) := by
      rw [← hj_mul_c b₁, ← hj_mul_c b₂, show jFun b₁ = j b₁ from rfl, show jFun b₂ = j b₂ from rfl, h]
    have h2 : num b₁ = num b₂ := IsFractionRing.injective A (FractionRing A) h1
    have h3 : algebraMap A B c * (b₁ - b₂) = 0 := by
      rw [mul_sub, hnum b₁, hnum b₂, h2, sub_self]
    exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hc _ (by rw [mul_comm]; exact h3))
  let j' : B →ₐ[A] ↥(integralClosure A (FractionRing A)) :=
    { toFun := fun b => ⟨j b, (Algebra.IsIntegral.isIntegral (R := A) b).map j⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun x y => Subtype.ext (map_mul j x y)
      map_zero' := Subtype.ext (map_zero j)
      map_add' := fun x y => Subtype.ext (map_add j x y)
      commutes' := fun a => Subtype.ext (j.commutes a) }
  have hj'_inj : Function.Injective j' := fun b₁ b₂ h => hj_inj (congrArg Subtype.val h)
  have hj'_surj : Function.Surjective j' := by
    rintro ⟨x, hx⟩
    let I : Ideal B :=
      { carrier := {d : B | ∃ b : B, j d * x = j b}
        add_mem' := by
          rintro d₁ d₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
          exact ⟨b₁ + b₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro r d ⟨b, h⟩
          exact ⟨r * b, by simp only [smul_eq_mul, map_mul, mul_assoc, h]⟩ }
    have hItop : I = ⊤ := by
      by_contra hIne
      obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hIne
      have ⟨hdomW, hicW⟩ := hloc M
      let W := Localization.AtPrime M
      let K := FractionRing W
      let fBW : B →+* W := algebraMap B W
      let fWK : W →+* K := algebraMap W K
      have hmap_ne : ∀ s ∈ nonZeroDivisors A, fWK (fBW (algebraMap A B s)) ≠ 0 := by
        intro s hs h0
        have hW0 : fBW (algebraMap A B s) = 0 := IsFractionRing.injective W K (by rwa [map_zero])
        obtain ⟨⟨u, hu⟩, hus⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl W _).mp hW0
        have hu0 : u = 0 := mem_nonZeroDivisors_iff_right.mp (hnzd s hs) u hus
        exact hu (hu0 ▸ M.zero_mem)
      let Φ : FractionRing A →+* K :=
        IsLocalization.lift (M := nonZeroDivisors A) (g := (fWK.comp fBW).comp (algebraMap A B))
          (fun s => (hmap_ne s.1 s.2).isUnit)
      have hΦ_alg : ∀ a : A, Φ (algebraMap A (FractionRing A) a) = fWK (fBW (algebraMap A B a)) :=
        fun a => IsLocalization.lift_eq _ a
      have hΦ_j : ∀ b : B, Φ (j b) = fWK (fBW b) := by
        intro b
        apply mul_left_cancel₀ (hmap_ne c hcA)
        rw [← hΦ_alg c, ← map_mul]
        change Φ (algebraMap A (FractionRing A) c * jFun b) = _
        rw [hj_mul_c b, hΦ_alg (num b), ← hnum b, map_mul, map_mul, ← hΦ_alg c]
      have hxW : IsIntegral W (Φ x) := by
        obtain ⟨p, hpMonic, hpEval⟩ := hx
        refine ⟨p.map (fBW.comp (algebraMap A B)), hpMonic.map _, ?_⟩
        have hcomp : (fWK.comp (fBW.comp (algebraMap A B))) =
            Φ.comp (algebraMap A (FractionRing A)) := by
          ext a; exact (hΦ_alg a).symm
        rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpEval, map_zero]
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := K)).mp hxW
      obtain ⟨⟨b, ⟨u, hu⟩⟩, hyu⟩ := IsLocalization.surj M.primeCompl y
      obtain ⟨⟨a, ⟨s, hs⟩⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors A) x
      let w : B := u * algebraMap A B a - b * algebraMap A B s
      have hwK : fWK (fBW w) = 0 := by
        have h1 : fWK (fBW (u * algebraMap A B a)) =
            Φ (j u) * (Φ x * Φ (algebraMap A (FractionRing A) s)) := by
          rw [map_mul, map_mul, ← hΦ_j u, ← hΦ_alg a, ← hxs, map_mul]
        have h2 : fWK (fBW (b * algebraMap A B s)) =
            (Φ x * Φ (j u)) * Φ (algebraMap A (FractionRing A) s) := by
          have hyuK : Φ x * fWK (fBW u) = fWK (fBW b) := by
            rw [← hy, ← map_mul, hyu]
          rw [map_mul, map_mul, ← hyuK, ← hΦ_j u, ← hΦ_alg s]
        change fWK (fBW (u * algebraMap A B a - b * algebraMap A B s)) = 0
        rw [map_sub, map_sub, h1, h2]
        ring
      have hwW : fBW w = 0 := IsFractionRing.injective W K (by rwa [map_zero])
      obtain ⟨⟨v, hv⟩, hvw⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl W _).mp hwW
      have hvu_mem : v * u ∈ I := by
        refine ⟨v * b, ?_⟩
        have hsUnit : IsUnit (algebraMap A (FractionRing A) s) :=
          IsLocalization.map_units (FractionRing A) ⟨s, hs⟩
        apply hsUnit.mul_right_cancel
        have hmul_eq : v * u * algebraMap A B a = v * b * algebraMap A B s := by
          have h0 : v * (u * algebraMap A B a - b * algebraMap A B s) = 0 := hvw
          linear_combination h0
        calc
          j (v * u) * x * algebraMap A (FractionRing A) s
              = j (v * u) * (x * algebraMap A (FractionRing A) s) := by ring
          _ = j (v * u) * algebraMap A (FractionRing A) a := by rw [hxs]
          _ = j (v * u * algebraMap A B a) := by
                rw [map_mul j (v * u) (algebraMap A B a), j.commutes]
          _ = j (v * b * algebraMap A B s) := by rw [hmul_eq]
          _ = j (v * b) * algebraMap A (FractionRing A) s := by
                rw [map_mul j (v * b) (algebraMap A B s), j.commutes]
      exact hMmax.isPrime.mul_notMem hv hu (hIM hvu_mem)
    have h1 : (1 : B) ∈ I := hItop.symm ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := h1
    refine ⟨b, Subtype.ext ?_⟩
    simpa [j'] using hb.symm
  exact ⟨AlgEquiv.ofBijective j' ⟨hj'_inj, hj'_surj⟩⟩

/-- Canonical additive equivalence between an `AddCommGrpCat`-stalk and a `CommRingCat`-stalk
when the underlying presheaves agree on sections and restrictions. -/
private lemma exists_stalkAddEquiv_commRingCat {X : TopCat.{u}}
    (M : TopCat.Presheaf AddCommGrpCat X) (F : TopCat.Presheaf CommRingCat X)
    (eObj : ∀ U : (TopologicalSpace.Opens X)ᵒᵖ, M.obj U ≃+ F.obj U)
    (eNat : ∀ {U V : (TopologicalSpace.Opens X)ᵒᵖ} (i : U ⟶ V) (s : M.obj U),
      eObj V (M.map i s) = F.map i (eObj U s)) (x : X) :
    ∃ e : M.stalk x ≃+ F.stalk x,
      ∀ (U : TopologicalSpace.Opens X) (hx : x ∈ U) (s : M.obj (.op U)),
        e (M.germ U x hx s) = F.germ U x hx (eObj (.op U) s) := by
  let coc : Limits.Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ M) :=
    { pt := AddCommGrpCat.of (F.stalk x)
      ι :=
        { app := fun U =>
            AddCommGrpCat.ofHom
              ((F.germ U.unop.1 x U.unop.2).hom.toAddMonoidHom.comp (eObj (.op U.unop.1)).toAddMonoidHom)
          naturality := fun U V i => by
            ext s
            change F.germ V.unop.1 x V.unop.2 (eObj (.op V.unop.1) (M.map ((TopologicalSpace.OpenNhds.inclusion x).op.map i) s)) =
              F.germ U.unop.1 x U.unop.2 (eObj (.op U.unop.1) s)
            erw [eNat]
            exact F.germ_res_apply ((TopologicalSpace.OpenNhds.inclusion x).map i.unop) x V.unop.2 _ } }
  let desc : M.stalk x ⟶ AddCommGrpCat.of (F.stalk x) := colimit.desc _ coc
  have hgerm : ∀ (U : TopologicalSpace.Opens X) (hx : x ∈ U) (s : M.obj (.op U)),
      desc (M.germ U x hx s) = F.germ U x hx (eObj (.op U) s) := by
    intro U hx s
    exact ConcreteCategory.congr_hom (colimit.ι_desc coc (op ⟨U, hx⟩)) s
  have hbij : Function.Bijective desc.hom := by
    constructor
    · intro a b hab
      obtain ⟨U, hxU, s, rfl⟩ := M.exists_germ_eq a
      obtain ⟨V, hxV, t, rfl⟩ := M.exists_germ_eq b
      change desc _ = desc _ at hab
      rw [hgerm, hgerm] at hab
      obtain ⟨W, hxW, iU, iV, heq⟩ := F.germ_eq x hxU hxV (eObj (.op U) s) (eObj (.op V) t) hab
      have hst : M.map iU.op s = M.map iV.op t :=
        (eObj (.op W)).injective (by rw [eNat, eNat]; exact heq)
      rw [← M.germ_res_apply iU x hxW s, ← M.germ_res_apply iV x hxW t, hst]
    · intro y
      obtain ⟨U, hxU, s, rfl⟩ := F.exists_germ_eq y
      refine ⟨M.germ U x hxU ((eObj (.op U)).symm s), ?_⟩
      rw [hgerm, AddEquiv.apply_symm_apply]
  exact ⟨AddEquiv.ofBijective desc.hom hbij, fun U hx s => hgerm U hx s⟩

private lemma spec_stalkIso_inv_algebraMap_comp_stalkMap
    (k : Type u) [Field k] (D : Scheme.{u}) (rho : D ⟶ Spec (CommRingCat.of k)) (x : D)
    [(rho x).asIdeal.IsPrime] (c : k) :
    (rho.stalkMap x).hom ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom
        (algebraMap k (Localization.AtPrime (rho x).asIdeal) c)) =
      D.presheaf.germ ⊤ x trivial (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
  have hspec := congrArg (fun f : CommRingCat.of k ⟶ (Spec (CommRingCat.of k)).presheaf.stalk (rho x) =>
    f.hom c) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of k) (x := rho x))
  have h1 : (Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom
      (algebraMap k (Localization.AtPrime (rho x).asIdeal) c) =
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (rho x) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := hspec
  rw [h1]
  have hgerm := congrArg (fun f : Γ(Spec (CommRingCat.of k), ⊤) ⟶ D.presheaf.stalk x =>
    f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
    (Scheme.Hom.germ_stalkMap rho ⊤ x trivial)
  exact hgerm

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of the normalization stalk sequence at an ordinary node `q`, bridged to
`exact_integralClosure_of_completion_node`. -/
private theorem stalk_exactness_at_node
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (rho : D ⟶ Spec (CommRingCat.of k)) [IsReduced D] [IsProper rho] [IsNoetherian D]
    (g : (∐ fun Z : irreducibleComponents D =>
      Spec (D.residueField Z.property.1.genericPoint)) ⟶ D)
    (hg : g = Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))
    [QuasiCompact g] [QuasiSeparated g] [IsFinite g.fromNormalization]
    (q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho)
    (r₀ r₁ : Scheme.Hom.normalization g)
    (hr₀ : g.fromNormalization r₀ = q.1) (hr₁ : g.fromNormalization r₁ = q.1)
    (hrne : r₀ ≠ r₁)
    (hr₀_cl : IsClosed ({r₀} : Set (Scheme.Hom.normalization g)))
    (e₀ : D.residueField q.1 ≃+* (Scheme.Hom.normalization g).residueField r₀)
    (e₁ : D.residueField q.1 ≃+* (Scheme.Hom.normalization g).residueField r₁)
    (he₀ : ∀ x, e₀ x = ((D.residueFieldCongr hr₀).inv ≫ g.fromNormalization.residueFieldMap r₀).hom x)
    (he₁ : ∀ x, e₁ x = ((D.residueFieldCongr hr₁).inv ≫ g.fromNormalization.residueFieldMap r₁).hom x)
    (Qsh : D.Modules)
    (δ : (Scheme.Modules.pushforward g.fromNormalization).obj
      (SheafOfModules.unit (Scheme.Hom.normalization g).ringCatSheaf) ⟶ Qsh)
    (φ : Qsh.presheaf.stalk q.1 →+ D.residueField q.1)
    (hφ_bij : Function.Bijective φ)
    (hφ_δ : ∀ (U : D.Opens) (hqU : q.1 ∈ U)
      (s : Γ((Scheme.Modules.pushforward g.fromNormalization).obj
        (SheafOfModules.unit (Scheme.Hom.normalization g).ringCatSheaf), U)),
      φ (((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map
          (Scheme.Modules.Hom.mapPresheaf δ))
        (((Scheme.Modules.pushforward g.fromNormalization).obj
          (SheafOfModules.unit (Scheme.Hom.normalization g).ringCatSheaf)).presheaf.germ U q.1 hqU s)) =
        nodalNormalizationBranchDifferenceValue D (Scheme.Hom.normalization g)
          g.fromNormalization q.1 r₀ r₁ hr₀ hr₁ e₀ e₁ hqU s) :
    let unitMod : D.Modules := SheafOfModules.unit D.ringCatSheaf
    let source : D.Modules := (Scheme.Modules.pushforward g.fromNormalization).obj
      (SheafOfModules.unit (Scheme.Hom.normalization g).ringCatSheaf)
    let u : unitMod ⟶ source := SheafOfModules.unitToPushforwardObjUnit g.fromNormalization.toRingCatSheafHom
    Function.Injective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map (Scheme.Modules.Hom.mapPresheaf u)) ∧
      AddMonoidHom.ker
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map (Scheme.Modules.Hom.mapPresheaf δ)).hom =
        AddMonoidHom.range
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map (Scheme.Modules.Hom.mapPresheaf u)).hom ∧
      Function.Surjective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map (Scheme.Modules.Hom.mapPresheaf δ)) := by
  intro unitMod source u
  let Dtilde := Scheme.Hom.normalization g
  let nu : Dtilde ⟶ D := g.fromNormalization
  have haff_nu : IsAffineHom nu := inferInstance
  let eφ : Qsh.presheaf.stalk q.1 ≃+ D.residueField q.1 := AddEquiv.ofBijective φ hφ_bij
  obtain ⟨eA, heA⟩ := exists_stalkAddEquiv_commRingCat
    unitMod.presheaf D.presheaf (fun _ => AddEquiv.refl _) (fun _ _ => rfl) q.1
  obtain ⟨eB, heB⟩ := exists_stalkAddEquiv_commRingCat
    source.presheaf (nu.base _* Dtilde.presheaf) (fun _ => AddEquiv.refl _) (fun _ _ => rfl) q.1
  let A := D.presheaf.stalk q.1
  let B := (nu.base _* Dtilde.presheaf).stalk q.1
  let α : A →+* B := ((TopCat.Presheaf.stalkFunctor CommRingCat q.1).map nu.c).hom
  let : Algebra A B := α.toAlgebra
  have hu_compat : ∀ a, eB (((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map
      (Scheme.Modules.Hom.mapPresheaf u)) a) = α (eA a) := by
    intro a
    obtain ⟨U, hqU, s, rfl⟩ := unitMod.presheaf.exists_germ_eq a
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change eB (source.presheaf.germ U q.1 hqU (nu.app U s)) = α (eA _)
    rw [heB U hqU (nu.app U s), heA U hqU s]
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U q.1 hqU nu.c s).symm
  -- Pick an affine open U containing q.1
  obtain ⟨U, hU, hqU, -⟩ := exists_isAffineOpen_mem_and_subset (x := q.1) (U := ⊤) trivial
  have hV : IsAffineOpen (nu ⁻¹ᵁ U) := hU.preimage nu
  let R := Γ(D, U)
  let T := Γ(Dtilde, nu ⁻¹ᵁ U)
  let yU : U := ⟨q.1, hqU⟩
  let p : Ideal R := (hU.primeIdealOf yU).asIdeal
  let : Algebra R T := (nu.app U).hom.toAlgebra
  let : Algebra R A := TopCat.Presheaf.algebra_section_stalk D.presheaf yU
  let : Algebra T B := ((nu.base _* Dtilde.presheaf).germ U q.1 hqU).hom.toAlgebra
  have hlocA : IsLocalization.AtPrime A p := hU.isLocalization_stalk yU
  have hlocB : IsLocalization (Algebra.algebraMapSubmonoid T p.primeCompl) B :=
    isLocalization_pushforwardStalk_of_isAffineHom nu hU hqU
  have hRnoeth : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hAnoeth : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A hRnoeth
  have hfinRT : Module.Finite R T := IsFinite.finite_app nu U hU
  have hTnoeth : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  obtain ⟨hinjRT, c, hcT_nzd, hcT⟩ := normalization_chart_conductor D g hg hU
  have htower : ∀ r : R, α (algebraMap R A r) = algebraMap T B (algebraMap R T r) := fun r =>
    TopCat.Presheaf.stalkFunctor_map_germ_apply U q.1 hqU nu.c r
  -- Verify the 4 hypotheses of exists_algEquiv_integralClosure_of_conductor for A → B
  have hIntAB : Algebra.IsIntegral A B := by
    constructor
    intro b
    obtain ⟨⟨t, ⟨_, s, hs, rfl⟩⟩, hbs⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid T p.primeCompl) b
    have hsUnit : IsUnit (algebraMap R A s) := IsLocalization.map_units A ⟨s, hs⟩
    let sInv : A := ↑hsUnit.unit⁻¹
    have hsInv : sInv * algebraMap R A s = 1 := by
      change (↑hsUnit.unit⁻¹ : A) * (↑hsUnit.unit : A) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hb_eq : b = α sInv * algebraMap T B t := by
      apply (hsUnit.map α).mul_right_cancel
      calc
        b * α (algebraMap R A s) = b * algebraMap T B (algebraMap R T s) := by rw [htower]
        _ = algebraMap T B t := hbs
        _ = α 1 * algebraMap T B t := by rw [map_one, one_mul]
        _ = α (sInv * algebraMap R A s) * algebraMap T B t := by rw [hsInv]
        _ = α sInv * algebraMap T B t * α (algebraMap R A s) := by rw [map_mul]; ring
    rw [hb_eq]
    have ht_int : IsIntegral R t := Algebra.IsIntegral.isIntegral (R := R) t
    have htB_int : IsIntegral A (algebraMap T B t) := by
      obtain ⟨P, hPmonic, hPeval⟩ := ht_int
      refine ⟨P.map (algebraMap R A), hPmonic.map _, ?_⟩
      have hcomp : (algebraMap A B).comp (algebraMap R A) =
          (algebraMap T B).comp (algebraMap R T) := by
        ext r; exact htower r
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hPeval, map_zero]
    exact IsIntegral.mul isIntegral_algebraMap htB_int
  have hinjAB : Function.Injective (algebraMap A B) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : α a = 0 := ha
    obtain ⟨⟨r, ⟨s, hs⟩⟩, hrs⟩ := IsLocalization.surj p.primeCompl a
    have hr0 : algebraMap T B (algebraMap R T r) = 0 := by
      rw [← htower r, ← hrs, map_mul, ha', zero_mul]
    obtain ⟨⟨_, u', hu', rfl⟩, hur⟩ :=
      (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid T p.primeCompl) B _).mp hr0
    have hurR : u' * r = 0 := hinjRT (by rw [map_mul, map_zero]; exact hur)
    have hzeroA : algebraMap R A r = 0 :=
      (IsLocalization.map_eq_zero_iff p.primeCompl A r).mpr ⟨⟨u', hu'⟩, hurR⟩
    rw [hzeroA] at hrs
    exact (IsLocalization.map_units A ⟨s, hs⟩).mul_right_cancel (by rw [hrs, zero_mul])
  have hcB_nzd : algebraMap A B (algebraMap R A c) ∈ nonZeroDivisors B := by
    change α (algebraMap R A c) ∈ nonZeroDivisors B
    rw [htower c]
    exact IsLocalization.map_nonZeroDivisors_le
      (Algebra.algebraMapSubmonoid T p.primeCompl) B (Submonoid.mem_map_of_mem _ hcT_nzd)
  have hcB_cond : ∀ b : B, ∃ a : A, algebraMap A B (algebraMap R A c) * b = algebraMap A B a := by
    intro b
    obtain ⟨⟨t, ⟨_, s, hs, rfl⟩⟩, hbs⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid T p.primeCompl) b
    obtain ⟨a, ha⟩ := hcT t
    refine ⟨IsLocalization.mk' A a ⟨s, hs⟩, ?_⟩
    have hsUnit : IsUnit (α (algebraMap R A s)) := (IsLocalization.map_units A ⟨s, hs⟩).map α
    apply hsUnit.mul_right_cancel
    have hmk : IsLocalization.mk' A a ⟨s, hs⟩ * algebraMap R A s = algebraMap R A a :=
      IsLocalization.mk'_spec A a ⟨s, hs⟩
    change α (algebraMap R A c) * b * α (algebraMap R A s) =
      α (IsLocalization.mk' A a ⟨s, hs⟩) * α (algebraMap R A s)
    calc
      α (algebraMap R A c) * b * α (algebraMap R A s)
          = α (algebraMap R A c) * (b * algebraMap T B (algebraMap R T s)) := by rw [htower s]; ring
      _ = algebraMap T B (algebraMap R T c * t) := by rw [hbs, htower c, map_mul]
      _ = algebraMap T B (algebraMap R T a) := congrArg (algebraMap T B) ha
      _ = α (algebraMap R A a) := (htower a).symm
      _ = α (IsLocalization.mk' A a ⟨s, hs⟩) * α (algebraMap R A s) := by rw [← map_mul, hmk]
  have hN : TauCeti.AlgebraicGeometry.IsNormalScheme Dtilde := by
    subst hg
    exact generic_coproduct_normalization_isNormal D
  have hloc_normal : ∀ (M : Ideal B) [M.IsMaximal],
      IsDomain (Localization.AtPrime M) ∧ IsIntegrallyClosed (Localization.AtPrime M) := by
    intro M hMmax
    let Q : Ideal T := M.comap (algebraMap T B)
    have hQprime : Q.IsPrime := Ideal.IsPrime.comap _
    have hQdisj : Disjoint (Algebra.algebraMapSubmonoid T p.primeCompl : Set T) (Q : Set T) := by
      rw [Set.disjoint_left]
      intro t htS htQ
      exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M htQ
        (IsLocalization.map_units B ⟨t, htS⟩))
    have hlocTQ : IsLocalization.AtPrime (Localization.AtPrime M) Q := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨t, ht⟩
        have htM : algebraMap T B t ∈ M.primeCompl := ht
        exact IsLocalization.map_units (Localization.AtPrime M) (⟨algebraMap T B t, htM⟩ : M.primeCompl)
      · intro z
        obtain ⟨⟨b, ⟨u', hu'⟩⟩, hzu⟩ := IsLocalization.surj M.primeCompl z
        obtain ⟨⟨t, ⟨s₁, hs₁⟩⟩, hbt⟩ :=
          IsLocalization.surj (Algebra.algebraMapSubmonoid T p.primeCompl) b
        obtain ⟨⟨v, ⟨s₂, hs₂⟩⟩, huv⟩ :=
          IsLocalization.surj (Algebra.algebraMapSubmonoid T p.primeCompl) u'
        dsimp only at hzu hbt huv
        have hvQ : v ∉ Q := by
          intro hv
          have huvM : u' * algebraMap T B s₂ ∈ M := huv ▸ hv
          exact hu' ((hMmax.isPrime.mem_or_mem huvM).resolve_right fun hs₂M =>
            Set.disjoint_left.mp hQdisj hs₂ hs₂M)
        have hs₁Q : s₁ ∉ Q := fun h => Set.disjoint_left.mp hQdisj hs₁ h
        refine ⟨⟨s₂ * t, ⟨s₁ * v, hQprime.mul_notMem hs₁Q hvQ⟩⟩, ?_⟩
        change z * algebraMap B (Localization.AtPrime M) (algebraMap T B (s₁ * v)) =
          algebraMap B (Localization.AtPrime M) (algebraMap T B (s₂ * t))
        simp only [map_mul]
        rw [← hbt, ← huv, map_mul, map_mul]
        calc
          z * (algebraMap B _ (algebraMap T B s₁) *
              (algebraMap B _ u' * algebraMap B _ (algebraMap T B s₂)))
              = (z * algebraMap B _ u') * algebraMap B _ (algebraMap T B s₁) *
                  algebraMap B _ (algebraMap T B s₂) := by ring
          _ = algebraMap B _ b * algebraMap B _ (algebraMap T B s₁) *
                algebraMap B _ (algebraMap T B s₂) := by rw [hzu]
          _ = algebraMap B _ (algebraMap T B s₂) *
                (algebraMap B _ b * algebraMap B _ (algebraMap T B s₁)) := by ring
      · intro t₁ t₂ h
        change algebraMap B (Localization.AtPrime M) (algebraMap T B t₁) =
          algebraMap B (Localization.AtPrime M) (algebraMap T B t₂) at h
        obtain ⟨⟨u', hu'⟩, hu_eq⟩ := IsLocalization.exists_of_eq (M := M.primeCompl) h
        obtain ⟨⟨v, ⟨s, hs⟩⟩, huv⟩ :=
          IsLocalization.surj (Algebra.algebraMapSubmonoid T p.primeCompl) u'
        dsimp only at huv
        have hvQ : v ∉ Q := by
          intro hv
          have huvM : u' * algebraMap T B s ∈ M := huv ▸ hv
          exact hu' ((hMmax.isPrime.mem_or_mem huvM).resolve_right fun hsM =>
            Set.disjoint_left.mp hQdisj hs hsM)
        have hvt : algebraMap T B (v * t₁) = algebraMap T B (v * t₂) := by
          rw [map_mul, map_mul, ← huv]
          calc
            u' * algebraMap T B s * algebraMap T B t₁
                = algebraMap T B s * (u' * algebraMap T B t₁) := by ring
            _ = algebraMap T B s * (u' * algebraMap T B t₂) := by rw [hu_eq]
            _ = u' * algebraMap T B s * algebraMap T B t₂ := by ring
        obtain ⟨⟨s', hs'⟩, hs'_eq⟩ :=
          IsLocalization.exists_of_eq (M := Algebra.algebraMapSubmonoid T p.primeCompl) hvt
        have hs'Q : s' ∉ Q := fun h => Set.disjoint_left.mp hQdisj hs' h
        refine ⟨⟨s' * v, hQprime.mul_notMem hs'Q hvQ⟩, ?_⟩
        simpa [mul_assoc] using hs'_eq
    let Qspec : PrimeSpectrum T := ⟨Q, hQprime⟩
    have hxV : hV.fromSpec Qspec ∈ nu ⁻¹ᵁ U := by
      have : hV.fromSpec Qspec ∈ Set.range hV.fromSpec := Set.mem_range_self Qspec
      rwa [hV.range_fromSpec] at this
    let xV : (nu ⁻¹ᵁ U : Dtilde.Opens) := ⟨hV.fromSpec Qspec, hxV⟩
    have hQeq : hV.primeIdealOf xV = Qspec :=
      hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf xV)
    let : Algebra T (Dtilde.presheaf.stalk (xV : Dtilde)) :=
      TopCat.Presheaf.algebra_section_stalk Dtilde.presheaf xV
    have hloc_stalk : IsLocalization.AtPrime (Dtilde.presheaf.stalk (xV : Dtilde)) Q := by
      have h := hV.isLocalization_stalk xV
      rwa [hQeq] at h
    let E := IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime M)
      (Dtilde.presheaf.stalk (xV : Dtilde))
    have hdom : IsDomain (Dtilde.presheaf.stalk (xV : Dtilde)) := hN.isDomain_stalk _
    have hic : IsIntegrallyClosed (Dtilde.presheaf.stalk (xV : Dtilde)) :=
      hN.isIntegrallyClosed_stalk _
    exact ⟨E.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E.symm.toRingEquiv⟩
  obtain ⟨eNorm⟩ := exists_algEquiv_integralClosure_of_conductor hinjAB (algebraMap R A c)
    hcB_nzd hcB_cond hloc_normal
  -- k-algebra structures on A and B
  let : (rho q.1).asIdeal.IsPrime := (rho q.1).isPrime
  let : Algebra k A :=
    RingHom.toAlgebra ((rho.stalkMap q.1).hom.comp
      ((Spec.stalkIso (CommRingCat.of k) (rho q.1)).inv.hom.comp
        (algebraMap k (Localization.AtPrime (rho q.1).asIdeal))))
  let : Algebra k B := (α.comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨eComp⟩ := q.2.2
  have hbranches := two_branches_and_residue_maps k D rho q
  -- Key identity: algebraMap k A c = germ ⊤ q.1 trivial (rho.app ⊤ ((ΓSpecIso k).inv c))
  have halg_kA : ∀ c : k, algebraMap k A c =
      D.presheaf.germ ⊤ q.1 trivial (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) :=
    fun c => spec_stalkIso_inv_algebraMap_comp_stalkMap k D rho q.1 c
  have hres_eq : algebraMap k (IsLocalRing.ResidueField A) =
      (rho.residueFieldMap q.1).hom.comp
        (Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom := by
    ext c
    change IsLocalRing.residue A (algebraMap k A c) =
      (rho.residueFieldMap q.1).hom ((Scheme.Spec.residueFieldIsoOfField (rho q.1)).inv.hom c)
    rw [halg_kA c]
    change D.evaluation (rho ⁻¹ᵁ ⊤) q.1 trivial (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) = _
    rw [← Scheme.evaluation_naturality_apply rho q.1 trivial ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)]
    congr 1
  have hres_bij : Function.Bijective (algebraMap k (IsLocalRing.ResidueField A)) := by
    rw [hres_eq]
    exact hbranches.1
  let e_q : k ≃+* D.residueField q.1 :=
    RingEquiv.ofBijective (algebraMap k (IsLocalRing.ResidueField A)) hres_bij
  -- Build the two branch residue k-algebra homs ε₀, ε₁ : B →ₐ[k] k
  let mkCocone : ∀ (r : Dtilde) (hr : nu r = q.1) (er : D.residueField q.1 ≃+* Dtilde.residueField r),
      Limits.Cocone ((TopologicalSpace.OpenNhds.inclusion q.1).op ⋙ (nu.base _* Dtilde.presheaf)) :=
    fun r hr er =>
      { pt := CommRingCat.of k
        ι :=
          { app := fun W =>
              CommRingCat.ofHom
                (e_q.symm.toRingHom.comp
                  (er.symm.toRingHom.comp
                    (Dtilde.evaluation (nu ⁻¹ᵁ W.unop.1) r
                      (by change nu r ∈ W.unop.1; rw [hr]; exact W.unop.2)).hom))
            naturality := fun W₁ W₂ i => by
              ext s
              let j' : W₂.unop.1 ⟶ W₁.unop.1 := (TopologicalSpace.OpenNhds.inclusion q.1).map i.unop
              change e_q.symm (er.symm (Dtilde.evaluation (nu ⁻¹ᵁ W₂.unop.1) r _
                  (Dtilde.presheaf.map ((TopologicalSpace.Opens.map nu.base).map j').op s))) =
                e_q.symm (er.symm (Dtilde.evaluation (nu ⁻¹ᵁ W₁.unop.1) r _ s))
              congr 2
              change Dtilde.residue r (Dtilde.presheaf.germ (nu ⁻¹ᵁ W₂.unop.1) r _
                  (Dtilde.presheaf.map ((TopologicalSpace.Opens.map nu.base).map j').op s)) =
                Dtilde.residue r (Dtilde.presheaf.germ (nu ⁻¹ᵁ W₁.unop.1) r _ s)
              rw [Dtilde.presheaf.germ_res_apply] } }
  have hα_germ : ∀ (W : D.Opens) (hqW : q.1 ∈ W) (s : Γ(D, W)),
      α (D.presheaf.germ W q.1 hqW s) =
        (nu.base _* Dtilde.presheaf).germ W q.1 hqW (nu.app W s) :=
    fun W hqW s => TopCat.Presheaf.stalkFunctor_map_germ_apply W q.1 hqW nu.c s
  let mkEps : ∀ (r : Dtilde) (hr : nu r = q.1) (er : D.residueField q.1 ≃+* Dtilde.residueField r)
      (_her : ∀ x, er x = ((D.residueFieldCongr hr).inv ≫ nu.residueFieldMap r).hom x), B →ₐ[k] k :=
    fun r hr er her =>
      let coc := mkCocone r hr er
      let fRing : B ⟶ CommRingCat.of k := colimit.desc _ coc
      { toRingHom := fRing.hom
        commutes' := fun c => by
          change fRing.hom (α (algebraMap k A c)) = c
          rw [halg_kA c, hα_germ ⊤ trivial]
          have hcol : fRing.hom ((nu.base _* Dtilde.presheaf).germ ⊤ q.1 trivial
              (nu.app ⊤ (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)))) =
              e_q.symm (er.symm (Dtilde.evaluation (nu ⁻¹ᵁ ⊤) r
                (by change nu r ∈ (⊤ : D.Opens); trivial)
                (nu.app ⊤ (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))))) :=
            ConcreteCategory.congr_hom (colimit.ι_desc coc (op ⟨⊤, trivial⟩)) _
          rw [hcol]
          apply e_q.injective
          rw [RingEquiv.apply_symm_apply]
          have heval : er.symm (Dtilde.evaluation (nu ⁻¹ᵁ ⊤) r
              (by change nu r ∈ (⊤ : D.Opens); trivial)
              (nu.app ⊤ (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)))) =
              D.evaluation ⊤ q.1 trivial (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
            apply er.injective
            rw [RingEquiv.apply_symm_apply, her]
            have hnat := Scheme.evaluation_naturality_apply nu r (V := (⊤ : D.Opens)) trivial
              (show Γ(D, ⊤) from rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
            rw [← hnat]
            change (nu.residueFieldMap r).hom (D.evaluation ⊤ (nu r) _ _) =
              (nu.residueFieldMap r).hom ((D.residueFieldCongr hr).inv.hom (D.evaluation ⊤ q.1 trivial _))
            congr 1
            have hcongr : ∀ {y : D} (hy : nu r = y) (s : Γ(D, ⊤)),
                D.evaluation ⊤ (nu r) trivial s = (D.residueFieldCongr hy).inv.hom (D.evaluation ⊤ y trivial s) := by
              rintro _ rfl _; simp
            exact hcongr hr _
          rw [heval]
          change D.evaluation ⊤ q.1 trivial (rho.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
            IsLocalRing.residue A (algebraMap k A c)
          rw [halg_kA c]
          rfl }
  let eps0 : B →ₐ[k] k := mkEps r₀ hr₀ e₀ he₀
  let eps1 : B →ₐ[k] k := mkEps r₁ hr₁ e₁ he₁
  have heps0_germ : ∀ (W : D.Opens) (hqW : q.1 ∈ W) (s : Γ(Dtilde, nu ⁻¹ᵁ W)),
      e_q (eps0 ((nu.base _* Dtilde.presheaf).germ W q.1 hqW s)) =
        e₀.symm (Dtilde.evaluation (nu ⁻¹ᵁ W) r₀ (by change nu r₀ ∈ W; rw [hr₀]; exact hqW) s) := by
    intro W hqW s
    have hcol : eps0 ((nu.base _* Dtilde.presheaf).germ W q.1 hqW s) =
        e_q.symm (e₀.symm (Dtilde.evaluation (nu ⁻¹ᵁ W) r₀
          (by change nu r₀ ∈ W; rw [hr₀]; exact hqW) s)) :=
      ConcreteCategory.congr_hom (colimit.ι_desc (mkCocone r₀ hr₀ e₀) (op ⟨W, hqW⟩)) s
    rw [hcol, RingEquiv.apply_symm_apply]
  have heps1_germ : ∀ (W : D.Opens) (hqW : q.1 ∈ W) (s : Γ(Dtilde, nu ⁻¹ᵁ W)),
      e_q (eps1 ((nu.base _* Dtilde.presheaf).germ W q.1 hqW s)) =
        e₁.symm (Dtilde.evaluation (nu ⁻¹ᵁ W) r₁ (by change nu r₁ ∈ W; rw [hr₁]; exact hqW) s) := by
    intro W hqW s
    have hcol : eps1 ((nu.base _* Dtilde.presheaf).germ W q.1 hqW s) =
        e_q.symm (e₁.symm (Dtilde.evaluation (nu ⁻¹ᵁ W) r₁
          (by change nu r₁ ∈ W; rw [hr₁]; exact hqW) s)) :=
      ConcreteCategory.congr_hom (colimit.ι_desc (mkCocone r₁ hr₁ e₁) (op ⟨W, hqW⟩)) s
    rw [hcol, RingEquiv.apply_symm_apply]
  -- eps0 and eps1 agree on A
  have hagreeB : ∀ a : A, eps0 (α a) = eps1 (α a) := by
    intro a
    obtain ⟨W, hqW, s, rfl⟩ := D.presheaf.exists_germ_eq a
    apply e_q.injective
    rw [hα_germ W hqW s, heps0_germ W hqW (nu.app W s), heps1_germ W hqW (nu.app W s)]
    have hcongr : ∀ {r : Dtilde} {y : D} (hy : nu r = y) (hyW : y ∈ W),
        D.evaluation W (nu r) (hy.symm ▸ hyW) s = (D.residueFieldCongr hy).inv.hom (D.evaluation W y hyW s) := by
      rintro r _ rfl _; simp
    have h0 : e₀.symm (Dtilde.evaluation (nu ⁻¹ᵁ W) r₀ (by change nu r₀ ∈ W; rw [hr₀]; exact hqW) (nu.app W s)) =
        D.evaluation W q.1 hqW s := by
      apply e₀.injective
      rw [RingEquiv.apply_symm_apply, he₀, ← Scheme.evaluation_naturality_apply nu r₀]
      change (nu.residueFieldMap r₀).hom (D.evaluation W (nu r₀) _ s) =
        (nu.residueFieldMap r₀).hom ((D.residueFieldCongr hr₀).inv.hom (D.evaluation W q.1 hqW s))
      exact congrArg (nu.residueFieldMap r₀).hom (hcongr hr₀ hqW)
    have h1 : e₁.symm (Dtilde.evaluation (nu ⁻¹ᵁ W) r₁ (by change nu r₁ ∈ W; rw [hr₁]; exact hqW) (nu.app W s)) =
        D.evaluation W q.1 hqW s := by
      apply e₁.injective
      rw [RingEquiv.apply_symm_apply, he₁, ← Scheme.evaluation_naturality_apply nu r₁]
      change (nu.residueFieldMap r₁).hom (D.evaluation W (nu r₁) _ s) =
        (nu.residueFieldMap r₁).hom ((D.residueFieldCongr hr₁).inv.hom (D.evaluation W q.1 hqW s))
      exact congrArg (nu.residueFieldMap r₁).hom (hcongr hr₁ hqW)
    rw [h0, h1]
  -- eps0 ≠ eps1 because r₀ ≠ r₁ are distinct points in the affine open nu ⁻¹ᵁ U with {r₀} closed
  have hneB : eps0 ≠ eps1 := by
    intro heq
    have hr0U : r₀ ∈ nu ⁻¹ᵁ U := by change nu r₀ ∈ U; rw [hr₀]; exact hqU
    have hr1U : r₁ ∈ nu ⁻¹ᵁ U := by change nu r₁ ∈ U; rw [hr₁]; exact hqU
    let P0 : PrimeSpectrum T := hV.primeIdealOf ⟨r₀, hr0U⟩
    let P1 : PrimeSpectrum T := hV.primeIdealOf ⟨r₁, hr1U⟩
    have hPne : P0 ≠ P1 := by
      intro hP
      have h0 := hV.fromSpec_primeIdealOf ⟨r₀, hr0U⟩
      have h1 := hV.fromSpec_primeIdealOf ⟨r₁, hr1U⟩
      exact hrne (h0.symm.trans ((congrArg hV.fromSpec hP).trans h1))
    have hP0max : P0.asIdeal.IsMaximal := by
      rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      have hpre : hV.fromSpec ⁻¹' {r₀} = {P0} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hz => hV.fromSpec.isOpenEmbedding.injective
            (hz.trans (hV.fromSpec_primeIdealOf ⟨r₀, hr0U⟩).symm),
          fun hz => hz ▸ hV.fromSpec_primeIdealOf ⟨r₀, hr0U⟩⟩
      rw [← hpre]
      exact hr₀_cl.preimage hV.fromSpec.continuous
    have hnotle : ¬ (P0.asIdeal ≤ P1.asIdeal) := fun hle =>
      hPne (PrimeSpectrum.ext (hP0max.eq_of_le P1.2.ne_top hle))
    obtain ⟨t, ht0, ht1⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have heval_zero_iff : ∀ (r : Dtilde) (hrU : r ∈ nu ⁻¹ᵁ U),
        Dtilde.evaluation (nu ⁻¹ᵁ U) r hrU t = 0 ↔ t ∈ (hV.primeIdealOf ⟨r, hrU⟩).asIdeal := by
      intro r hrU
      let : Algebra T (Dtilde.presheaf.stalk r) :=
        TopCat.Presheaf.algebra_section_stalk Dtilde.presheaf ⟨r, hrU⟩
      have := hV.isLocalization_stalk ⟨r, hrU⟩
      rw [Scheme.evaluation_eq_zero_iff_notMem_basicOpen, Scheme.mem_basicOpen Dtilde t r hrU]
      have hu := IsLocalization.AtPrime.isUnit_to_map_iff (Dtilde.presheaf.stalk r)
        (hV.primeIdealOf ⟨r, hrU⟩).asIdeal t
      change ¬ IsUnit (algebraMap T (Dtilde.presheaf.stalk r) t) ↔ _
      rw [hu]
      exact not_not
    have hval0 : Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr0U t = 0 := (heval_zero_iff r₀ hr0U).mpr ht0
    have hval1 : Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr1U t ≠ 0 :=
      mt (heval_zero_iff r₁ hr1U).mp ht1
    have hEq_t := congrArg (fun f : B →ₐ[k] k =>
      e_q (f ((nu.base _* Dtilde.presheaf).germ U q.1 hqU t))) heq
    rw [heps0_germ U hqU t, heps1_germ U hqU t, hval0, map_zero] at hEq_t
    exact hval1 (by
      have h0 := congrArg e₁ hEq_t.symm
      simpa using h0)
  -- Transport eps0, eps1 across eNorm : B ≃ₐ[A] integralClosure A (FractionRing A)
  let ε₀ : ↥(integralClosure A (FractionRing A)) →ₐ[k] k :=
    eps0.comp (eNorm.symm.toAlgHom.restrictScalars k)
  let ε₁ : ↥(integralClosure A (FractionRing A)) →ₐ[k] k :=
    eps1.comp (eNorm.symm.toAlgHom.restrictScalars k)
  have hagreeIC : ∀ a : A, ε₀ (algebraMap A _ a) = ε₁ (algebraMap A _ a) := by
    intro a
    change eps0 (eNorm.symm (algebraMap A _ a)) = eps1 (eNorm.symm (algebraMap A _ a))
    rw [eNorm.symm.commutes a]
    exact hagreeB a
  have hneIC : ε₀ ≠ ε₁ := by
    intro h
    apply hneB
    ext b
    have := congrArg (fun f : ↥(integralClosure A (FractionRing A)) →ₐ[k] k => f (eNorm b)) h
    simpa [ε₀, ε₁] using this
  have ⟨_, hsurjIC, hexactIC⟩ :=
    exact_integralClosure_of_completion_node k A hres_bij eComp ε₀ ε₁ hagreeIC hneIC
  have hδ_compat : ∀ b : source.presheaf.stalk q.1,
      eφ (((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map
          (Scheme.Modules.Hom.mapPresheaf δ)) b) =
        e_q (ε₀ (eNorm (eB b)) - ε₁ (eNorm (eB b))) := by
    intro b
    obtain ⟨W, hqW, s, rfl⟩ := source.presheaf.exists_germ_eq b
    change φ (((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map
        (Scheme.Modules.Hom.mapPresheaf δ)) (source.presheaf.germ W q.1 hqW s)) = _
    rw [hφ_δ W hqW s]
    dsimp only [nodalNormalizationBranchDifferenceValue]
    rw [map_sub]
    change _ = e_q (eps0 (eNorm.symm (eNorm (eB (source.presheaf.germ W q.1 hqW s))))) -
      e_q (eps1 (eNorm.symm (eNorm (eB (source.presheaf.germ W q.1 hqW s)))))
    rw [eNorm.symm_apply_apply, heB W hqW s]
    change _ = e_q (eps0 ((nu.base _* Dtilde.presheaf).germ W q.1 hqW s)) -
      e_q (eps1 ((nu.base _* Dtilde.presheaf).germ W q.1 hqW s))
    rw [heps0_germ W hqW s, heps1_germ W hqW s]
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ h
    have h' := congrArg eB h
    rw [hu_compat a₁, hu_compat a₂] at h'
    exact eA.injective (hinjAB h')
  · ext b
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hb
      have h0 : e_q (ε₀ (eNorm (eB b)) - ε₁ (eNorm (eB b))) = 0 := by
        rw [← hδ_compat b]
        change φ (((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map
          (Scheme.Modules.Hom.mapPresheaf δ)) b) = 0
        rw [hb, map_zero]
      have hsub0 : ε₀ (eNorm (eB b)) - ε₁ (eNorm (eB b)) = 0 :=
        e_q.injective (by rw [h0, map_zero])
      obtain ⟨a, ha⟩ := (hexactIC (eNorm (eB b))).mp hsub0
      refine ⟨eA.symm a, ?_⟩
      apply eB.injective
      rw [hu_compat, eA.apply_symm_apply]
      apply eNorm.injective
      change eNorm (algebraMap A B a) = eNorm (eB b)
      rw [eNorm.commutes a]
      exact ha
    · rintro ⟨a, rfl⟩
      apply eφ.injective
      rw [map_zero, hδ_compat, hu_compat]
      change e_q (ε₀ (eNorm (algebraMap A B (eA a))) - ε₁ (eNorm (algebraMap A B (eA a)))) = 0
      rw [eNorm.commutes (eA a)]
      have h0 : ε₀ (algebraMap A _ (eA a)) - ε₁ (algebraMap A _ (eA a)) = 0 :=
        sub_eq_zero.mpr (hagreeIC (eA a))
      rw [h0, map_zero]
  · intro y
    obtain ⟨t, ht⟩ := hsurjIC (e_q.symm (eφ y))
    refine ⟨eB.symm (eNorm.symm t), ?_⟩
    apply eφ.injective
    dsimp only at ht
    rw [hδ_compat, eB.apply_symm_apply, eNorm.apply_symm_apply, ht, RingEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- For an algebraically closed field `k` and a proper reduced pure one-dimensional `k`-scheme
`D` whose completed local rings at closed points satisfy the `prestableFamily_geometricFiber_nodal` alternatives
`k[[t]]` or `k[[u,v]]/(u*v)`, let `g` be the canonical map from the coproduct of `Spec` of the
residue fields at the generic points of the irreducible components, `Dtilde` its relative
normalization `Scheme.Hom.normalization g`, and `nu` the map `Scheme.Hom.fromNormalization g`.
For every ordering `e` of the two normalization branches at each ordinary node, let `u` be the
structure morphism `O_D -> nu_* O_Dtilde` induced by `nu.app` through
`SheafOfModules.unitToPushforwardObjUnit`, and let `delta` be `branchDifference` for that
ordering. The quotient is the finite biproduct of `Scheme.skyscraperResidueField` on
`«def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus»`. Then `u` followed by `delta` is zero. On underlying abelian-sheaf stalks at every
point `x`, `u_x` is injective, the kernel of `delta_x` equals the image of `u_x`, and `delta_x`
is surjective. At a node `q` the quotient stalk is the residue field of `q`, and `delta_q` is
the difference of the two residue evaluations of germs in the actual pushforward stalk
`B = (nu_* O_Dtilde)_q`. Off the node locus the quotient stalk is zero and `u_x` is an
isomorphism. Neither exactness nor a completed identification of `B` with `k[[u]] x k[[v]]`,
nor a product decomposition of the two uncompleted branch local rings, is a hypothesis. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.stalk_exactness"]
lemma stalk_exactness
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (rho : D ⟶ Spec (CommRingCat.of k)) [IsReduced D] [IsProper rho]
    (hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [hPrime : (rho x).asIdeal.IsPrime]
        [A : Algebra k (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) (rho x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime (rho x).asIdeal)))) →
      (Nonempty
          (AlgEquiv k
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x)) (PowerSeries k)) ∨
        Nonempty
          (AlgEquiv k
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x))
            (MvPowerSeries (Fin 2) k ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
                  Set (MvPowerSeries (Fin 2) k))))))
    :
    let g := Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := generic_residue_field_coproduct_quasi_compact k D rho
    letI : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated k D rho
    let Dtilde := Scheme.Hom.normalization g
    let nu := Scheme.Hom.fromNormalization g
    ∀ (e : ∀ q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1),
    letI : Finite (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))) :=
      (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
        k D rho hDim hCompleted).1
    letI : Finite («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho) :=
      Finite.of_equiv (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D)))
        (Equiv.ofInjective (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => (q.1 : D))
          (fun a b h => Subtype.ext h)).symm
    letI : Fintype («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho) := Fintype.ofFinite _
    letI : DecidableEq («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho) := Classical.decEq _
    letI : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
    letI : HasBiproduct (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q.1) := HasBiproduct.of_hasProduct _
    let source : D.Modules :=
      (Scheme.Modules.pushforward nu).obj (SheafOfModules.unit Dtilde.ringCatSheaf)
    let u : SheafOfModules.unit D.ringCatSheaf ⟶ source :=
      SheafOfModules.unitToPushforwardObjUnit nu.toRingCatSheafHom
    let Qsh : D.Modules :=
      ⨁ fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q.1
    let δ : source ⟶ Qsh :=
      branchDifference nu (fun q => q.1) (fun q j => (e q j).val) (fun q j => (e q j).property)
        (fun q j => by
          let b := e q j
          let hbranches := two_branches_and_residue_maps k D rho q
          exact (Function.Bijective.of_comp_iff
            (((D.residueFieldCongr b.property).inv ≫ nu.residueFieldMap b.val).hom) hbranches.1).mp
            (hbranches.2.2 b).2.1)
    let QshS : SheafOfModules D.ringCatSheaf := Qsh
    let z : SheafOfModules.unit D.ringCatSheaf ⟶ QshS := 0
    (∀ (U : (D.Opens)ᵒᵖ) (a : D.ringCatSheaf.obj.obj U),
        u.val.app U a = nu.toRingCatSheafHom.hom.app U a) ∧
    (∀ (U : D.Opens),
        nu.toRingCatSheafHom.hom.app (op U) =
          (forget₂ CommRingCat RingCat).map (nu.app U)) ∧
    u ≫ δ = z ∧
    (biproduct.isoProduct (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q.1)).hom ≫
        (biproduct.isoProduct (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q.1)).inv =
      𝟙 (⨁ fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q.1) ∧
    (∀ x : D,
      Function.Injective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
            (Scheme.Modules.Hom.mapPresheaf u)) ∧
        AddMonoidHom.ker
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf δ)).hom =
          AddMonoidHom.range
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf u)).hom ∧
        Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
            (Scheme.Modules.Hom.mapPresheaf δ))) ∧
    (∀ q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho,
      let b₀ := e q 0
      let b₁ := e q 1
      let r₀ : Dtilde := b₀.val
      let r₁ : Dtilde := b₁.val
      let hr₀ : nu r₀ = q.1 := b₀.property
      let hr₁ : nu r₁ = q.1 := b₁.property
      let residueMap (b : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1) :=
        ((D.residueFieldCongr b.property).inv ≫ nu.residueFieldMap b.val).hom
      let hbranches := two_branches_and_residue_maps k D rho q
      let hbij (b : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1) :
          Function.Bijective (residueMap b) :=
        (Function.Bijective.of_comp_iff (⇑(residueMap b)) hbranches.1).mp
          (hbranches.2.2 b).2.1
      let e₀ : D.residueField q.1 ≃+* Dtilde.residueField r₀ :=
        RingEquiv.ofBijective (residueMap b₀) (hbij b₀)
      let e₁ : D.residueField q.1 ≃+* Dtilde.residueField r₁ :=
        RingEquiv.ofBijective (residueMap b₁) (hbij b₁)
      let B := source.presheaf.stalk q.1
      let δq : B ⟶ Qsh.presheaf.stalk q.1 :=
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map
          (Scheme.Modules.Hom.mapPresheaf δ)
      (∀ x, e₀ x = residueMap b₀ x) ∧
      (∀ x, e₁ x = residueMap b₁ x) ∧
      (∃ φ : Qsh.presheaf.stalk q.1 →+ D.residueField q.1,
        (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
          φ (Qsh.presheaf.germ U q.1 hqU s) =
            D.skyscraperResidueFieldEquiv q.1 hqU
              ((biproduct.π (fun q' : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q'.1) q).app U s)) ∧
        Function.Bijective φ) ∧
      (∀ (φ ψ : Qsh.presheaf.stalk q.1 →+ D.residueField q.1),
        (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
          φ (Qsh.presheaf.germ U q.1 hqU s) =
            D.skyscraperResidueFieldEquiv q.1 hqU
              ((biproduct.π (fun q' : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q'.1) q).app U s)) →
        (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
          ψ (Qsh.presheaf.germ U q.1 hqU s) =
            D.skyscraperResidueFieldEquiv q.1 hqU
              ((biproduct.π (fun q' : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q'.1) q).app U s)) →
        φ = ψ) ∧
      (∀ (φ : Qsh.presheaf.stalk q.1 →+ D.residueField q.1),
        (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
          φ (Qsh.presheaf.germ U q.1 hqU s) =
            D.skyscraperResidueFieldEquiv q.1 hqU
              ((biproduct.π (fun q' : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho => D.skyscraperResidueField q'.1) q).app U s)) →
        ∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(source, U)),
          φ (δq (source.presheaf.germ U q.1 hqU s)) =
            nodalNormalizationBranchDifferenceValue D Dtilde nu q.1 r₀ r₁ hr₀ hr₁ e₀ e₁ hqU s)) ∧
    (∀ x : D, (∀ q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho, q.1 ≠ x) →
      (∀ y : Qsh.presheaf.stalk x, y = 0) ∧
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        (Scheme.Modules.Hom.mapPresheaf u))) := by
  intro g Dtilde nu e source u Qsh δ QshS z
  have hfg := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
    k D rho hDim hCompleted
  let : QuasiCompact g := generic_residue_field_coproduct_quasi_compact k D rho
  let : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated k D rho
  let NodeLocus := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» k D rho
  let : Finite (Set.range (fun q : NodeLocus => (q.1 : D))) := hfg.1
  let : Finite NodeLocus :=
    Finite.of_equiv (Set.range (fun q : NodeLocus => (q.1 : D)))
      (Equiv.ofInjective (fun q : NodeLocus => (q.1 : D)) (fun a b h => Subtype.ext h)).symm
  let : Fintype NodeLocus := Fintype.ofFinite _
  let : DecidableEq NodeLocus := Classical.decEq _
  let : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
  let : HasBiproduct (fun q : NodeLocus => D.skyscraperResidueField q.1) :=
    HasBiproduct.of_hasProduct _
  have hNoethD : IsNoetherian D := by
    have : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
    have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian rho
    have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace rho
    exact {}
  obtain ⟨_, _, _, hfin_nu, _, _, hiso_smooth, _⟩ := hfg.2.2.2
  have hfin : IsFinite nu := hfin_nu
  have haff_nu : IsAffineHom nu := inferInstance
  let unitMod : D.Modules := SheafOfModules.unit D.ringCatSheaf
  let uMod : unitMod ⟶ source := u
  -- Conjuncts 1, 2, 4 are immediate
  have h1 : ∀ (U : (D.Opens)ᵒᵖ) (a : D.ringCatSheaf.obj.obj U),
      u.val.app U a = nu.toRingCatSheafHom.hom.app U a := fun _ _ => rfl
  have h2 : ∀ (U : D.Opens),
      nu.toRingCatSheafHom.hom.app (op U) = (forget₂ CommRingCat RingCat).map (nu.app U) :=
    fun _ => rfl
  have h4 : (biproduct.isoProduct (fun q : NodeLocus => D.skyscraperResidueField q.1)).hom ≫
      (biproduct.isoProduct (fun q : NodeLocus => D.skyscraperResidueField q.1)).inv =
      𝟙 (⨁ fun q : NodeLocus => D.skyscraperResidueField q.1) :=
    Iso.hom_inv_id _
  -- Helper: vanishing of a section of Qsh when every biproduct component vanishes
  have hQsh_eq_zero : ∀ (U : D.Opens) (s : Γ(Qsh, U)),
      (∀ q : NodeLocus, (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U s = 0) →
      s = 0 := by
    intro U s hs
    have hsum : ∑ q : NodeLocus,
        (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q ≫
          biproduct.ι (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q) = 𝟙 Qsh :=
      biproduct.total
    have h1s : (𝟙 Qsh : Qsh ⟶ Qsh).app U s = s := rfl
    rw [← h1s, ← hsum]
    have hsum_app : ∀ (S : Finset NodeLocus) (f : NodeLocus → (Qsh ⟶ Qsh)),
        (∑ q ∈ S, f q).app U s = ∑ q ∈ S, (f q).app U s := by
      intro S f
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((f a).app U s + ·) ih
    rw [hsum_app]
    refine Finset.sum_eq_zero fun q _ => ?_
    change (biproduct.ι (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U
      ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U s) = 0
    rw [hs q, map_zero]
  -- Helper: evaluate a component of δ on an open containing q.1
  have hδ_π_app : ∀ (q : NodeLocus) (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(source, U)),
      D.skyscraperResidueFieldEquiv q.1 hqU
        ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U (δ.app U s)) =
      nodalNormalizationBranchDifferenceValue D Dtilde nu q.1 (e q 0).1 (e q 1).1
        (e q 0).2 (e q 1).2
        (RingEquiv.ofBijective (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom)
          ((Function.Bijective.of_comp_iff
            (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom)
            (two_branches_and_residue_maps k D rho q).1).mp
            ((two_branches_and_residue_maps k D rho q).2.2 (e q 0)).2.1))
        (RingEquiv.ofBijective (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom)
          ((Function.Bijective.of_comp_iff
            (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom)
            (two_branches_and_residue_maps k D rho q).1).mp
            ((two_branches_and_residue_maps k D rho q).2.2 (e q 1)).2.1))
        hqU s := by
    intro q U hqU s
    classical
    have hbij0 : Function.Bijective (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom) :=
      (Function.Bijective.of_comp_iff
        (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom)
        (two_branches_and_residue_maps k D rho q).1).mp
        ((two_branches_and_residue_maps k D rho q).2.2 (e q 0)).2.1
    have hbij1 : Function.Bijective (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom) :=
      (Function.Bijective.of_comp_iff
        (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom)
        (two_branches_and_residue_maps k D rho q).1).mp
        ((two_branches_and_residue_maps k D rho q).2.2 (e q 1)).2.1
    have hcomp : δ ≫ biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q =
        nodalNormalizationBranchDifferenceComponent Dtilde D nu q.1 (e q 0).1 (e q 1).1
          (e q 0).2 (e q 1).2 hbij0 hbij1 :=
      biproduct.lift_π _ q
    have hval : (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U (δ.app U s) =
        (nodalNormalizationBranchDifferenceComponent Dtilde D nu q.1 (e q 0).1 (e q 1).1
          (e q 0).2 (e q 1).2 hbij0 hbij1).app U s := by
      exact ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f U) hcomp) s
    rw [hval]
    exact nodalNormalizationBranchDifferenceComponent_app Dtilde D nu q.1 (e q 0).1 (e q 1).1
      (e q 0).2 (e q 1).2 hbij0 hbij1 hqU s
  -- Conjunct 3: u ≫ δ = 0
  have h3 : u ≫ δ = z := by
    change (uMod ≫ δ : unitMod ⟶ Qsh) = 0
    refine biproduct.hom_ext _ _ fun q => ?_
    rw [Category.assoc, zero_comp]
    apply (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := D)).map_injective
    refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <| LinearMap.ext fun a => ?_
    change (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U.unop
      (δ.app U.unop (uMod.app U.unop a)) = 0
    by_cases hqU : q.1 ∈ U.unop
    · apply (D.skyscraperResidueFieldEquiv q.1 hqU).injective
      rw [map_zero, hδ_π_app q U.unop hqU (uMod.app U.unop a)]
      dsimp only [nodalNormalizationBranchDifferenceValue]
      have heval : ∀ (j : Fin 2),
          let b := e q j
          let e_j : D.residueField q.1 ≃+* Dtilde.residueField b.1 :=
            RingEquiv.ofBijective (((D.residueFieldCongr b.2).inv ≫ nu.residueFieldMap b.1).hom)
              ((Function.Bijective.of_comp_iff
                (((D.residueFieldCongr b.2).inv ≫ nu.residueFieldMap b.1).hom)
                (two_branches_and_residue_maps k D rho q).1).mp
                ((two_branches_and_residue_maps k D rho q).2.2 b).2.1)
          e_j.symm (Dtilde.evaluation (nu ⁻¹ᵁ U.unop) b.1 (by change nu b.1 ∈ U.unop; rw [show nu b.1 = q.1 from b.2]; exact hqU)
            (uMod.app U.unop a)) = D.evaluation U.unop q.1 hqU a := by
        intro j b e_j
        apply e_j.injective
        rw [RingEquiv.apply_symm_apply]
        have hb : nu b.1 = q.1 := b.2
        change Dtilde.evaluation (nu ⁻¹ᵁ U.unop) b.1 _ (nu.app U.unop a) =
          (nu.residueFieldMap b.1).hom ((D.residueFieldCongr hb).inv.hom (D.evaluation U.unop q.1 hqU a))
        have hnat := Scheme.evaluation_naturality_apply nu b.1
          (by change nu b.1 ∈ U.unop; rw [hb]; exact hqU) a
        rw [← hnat]
        congr 1
        have hcongr : ∀ (y : D) (hy : nu b.1 = y) (hyU : y ∈ U.unop),
            (D.residueFieldCongr hy).inv.hom (D.evaluation U.unop y hyU a) =
              D.evaluation U.unop (nu b.1) (hy.symm ▸ hyU) a := by
          rintro _ rfl _; simp
        exact (hcongr q.1 hb hqU).symm
      rw [heval 0, heval 1, sub_self]
    · exact (D.subsingleton_skyscraperResidueField q.1 hqU).elim _ _
  -- Conjunct 6: skyscraper stalk identification at each node q
  have h6_phi : ∀ q : NodeLocus,
      ∃ φ : Qsh.presheaf.stalk q.1 →+ D.residueField q.1,
        (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
          φ (Qsh.presheaf.germ U q.1 hqU s) =
            D.skyscraperResidueFieldEquiv q.1 hqU
              ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U s)) ∧
        Function.Bijective φ := by
    intro q
    let φCocone : Limits.Cocone ((TopologicalSpace.OpenNhds.inclusion q.1).op ⋙ Qsh.presheaf) :=
      { pt := AddCommGrpCat.of (D.residueField q.1)
        ι :=
          { app := fun U =>
              (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U.unop.1 ≫
                AddCommGrpCat.ofHom (D.skyscraperResidueFieldEquiv q.1 U.unop.2).toAddMonoidHom
            naturality := fun U V i => by
              ext s
              let j : V.unop.1 ⟶ U.unop.1 := (TopologicalSpace.OpenNhds.inclusion q.1).map i.unop
              change D.skyscraperResidueFieldEquiv q.1 V.unop.2
                  ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app V.unop.1
                    (Qsh.presheaf.map j.op s)) =
                D.skyscraperResidueFieldEquiv q.1 U.unop.2
                  ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U.unop.1 s)
              have hnat := ConcreteCategory.congr_hom
                ((Scheme.Modules.Hom.mapPresheaf
                  (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q)).naturality
                  j.op) s
              change (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app V.unop.1
                  (Qsh.presheaf.map j.op s) =
                (D.skyscraperResidueField q.1).presheaf.map j.op
                  ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U.unop.1 s) at hnat
              rw [hnat]
              exact D.skyscraperResidueFieldEquiv_map q.1 j V.unop.2 _ } }
    let φHom : Qsh.presheaf.stalk q.1 ⟶ AddCommGrpCat.of (D.residueField q.1) :=
      colimit.desc _ φCocone
    have hφ_germ : ∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
        φHom.hom (Qsh.presheaf.germ U q.1 hqU s) =
          D.skyscraperResidueFieldEquiv q.1 hqU
            ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U s) := by
      intro U hqU s
      exact ConcreteCategory.congr_hom (colimit.ι_desc φCocone (op ⟨U, hqU⟩)) s
    refine ⟨φHom.hom, hφ_germ, ?_, ?_⟩
    · -- Injective
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨U, hqU, s, rfl⟩ := Qsh.presheaf.exists_germ_eq y
      rw [hφ_germ U hqU s] at hy
      let others : Set D := ⋃ (q' : NodeLocus) (_ : q' ≠ q), ({q'.1} : Set D)
      have hcl_others : IsClosed others :=
        isClosed_iUnion_of_finite fun q' => isClosed_iUnion_of_finite fun _ => q'.2.1
      let V : D.Opens := U ⊓ ⟨othersᶜ, hcl_others.isOpen_compl⟩
      have hqV : q.1 ∈ V := ⟨hqU, fun hmem => by
        simp only [others, Set.mem_iUnion, Set.mem_singleton_iff] at hmem
        obtain ⟨q', hne, heq⟩ := hmem
        exact hne (Subtype.ext heq.symm)⟩
      have hVU : V ≤ U := inf_le_left
      have hsV : Qsh.presheaf.map (homOfLE hVU).op s = 0 := by
        apply hQsh_eq_zero V
        intro q'
        by_cases hqq' : q' = q
        · rw [hqq']
          apply (D.skyscraperResidueFieldEquiv q.1 hqV).injective
          rw [map_zero]
          have hnat := ConcreteCategory.congr_hom
            ((Scheme.Modules.Hom.mapPresheaf
              (biproduct.π (fun q'' : NodeLocus => D.skyscraperResidueField q''.1) q)).naturality
              (homOfLE hVU).op) s
          change (biproduct.π (fun q'' : NodeLocus => D.skyscraperResidueField q''.1) q).app V
              (Qsh.presheaf.map (homOfLE hVU).op s) =
            (D.skyscraperResidueField q.1).presheaf.map (homOfLE hVU).op
              ((biproduct.π (fun q'' : NodeLocus => D.skyscraperResidueField q''.1) q).app U s) at hnat
          rw [hnat, D.skyscraperResidueFieldEquiv_map q.1 (homOfLE hVU) hqV, hy]
        · have hnot : q'.1 ∉ V := fun hmem => hmem.2 (Set.mem_iUnion.mpr ⟨q', Set.mem_iUnion.mpr ⟨hqq', rfl⟩⟩)
          exact (D.subsingleton_skyscraperResidueField q'.1 hnot).elim _ _
      rw [← Qsh.presheaf.germ_res_apply (homOfLE hVU) q.1 hqV s, hsV, map_zero]
    · -- Surjective
      intro c
      let s0 : Γ(D.skyscraperResidueField q.1, ⊤) :=
        (D.skyscraperResidueFieldEquiv q.1 trivial).symm c
      let s : Γ(Qsh, ⊤) :=
        (biproduct.ι (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app ⊤ s0
      refine ⟨Qsh.presheaf.germ ⊤ q.1 trivial s, ?_⟩
      rw [hφ_germ ⊤ trivial s]
      have hcomp : biproduct.ι (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q ≫
          biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q = 𝟙 _ :=
        biproduct.ι_π_self _ q
      have hval : (biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app ⊤ s = s0 :=
        ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f ⊤) hcomp) s0
      rw [hval]
      exact AddEquiv.apply_symm_apply _ c
  have h6_uniq : ∀ (q : NodeLocus) (φ ψ : Qsh.presheaf.stalk q.1 →+ D.residueField q.1),
      (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
        φ (Qsh.presheaf.germ U q.1 hqU s) =
          D.skyscraperResidueFieldEquiv q.1 hqU
            ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U s)) →
      (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
        ψ (Qsh.presheaf.germ U q.1 hqU s) =
          D.skyscraperResidueFieldEquiv q.1 hqU
            ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U s)) →
      φ = ψ := by
    intro q φ ψ hφ hψ
    ext y
    obtain ⟨U, hqU, s, rfl⟩ := Qsh.presheaf.exists_germ_eq y
    rw [hφ U hqU s, hψ U hqU s]
  have h6_δ : ∀ (q : NodeLocus) (φ : Qsh.presheaf.stalk q.1 →+ D.residueField q.1),
      (∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(Qsh, U)),
        φ (Qsh.presheaf.germ U q.1 hqU s) =
          D.skyscraperResidueFieldEquiv q.1 hqU
            ((biproduct.π (fun q' : NodeLocus => D.skyscraperResidueField q'.1) q).app U s)) →
      ∀ (U : D.Opens) (hqU : q.1 ∈ U) (s : Γ(source, U)),
        φ (((TopCat.Presheaf.stalkFunctor AddCommGrpCat q.1).map
            (Scheme.Modules.Hom.mapPresheaf δ)) (source.presheaf.germ U q.1 hqU s)) =
          nodalNormalizationBranchDifferenceValue D Dtilde nu q.1 (e q 0).1 (e q 1).1
            (e q 0).2 (e q 1).2
            (RingEquiv.ofBijective (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom)
              ((Function.Bijective.of_comp_iff
                (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom)
                (two_branches_and_residue_maps k D rho q).1).mp
                ((two_branches_and_residue_maps k D rho q).2.2 (e q 0)).2.1))
            (RingEquiv.ofBijective (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom)
              ((Function.Bijective.of_comp_iff
                (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom)
                (two_branches_and_residue_maps k D rho q).1).mp
                ((two_branches_and_residue_maps k D rho q).2.2 (e q 1)).2.1))
            hqU s := by
    intro q φ hφ U hqU s
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply U q.1 hqU (Scheme.Modules.Hom.mapPresheaf δ) s]
    change φ (Qsh.presheaf.germ U q.1 hqU (δ.app U s)) = _
    rw [hφ U hqU (δ.app U s)]
    exact hδ_π_app q U hqU s
  -- Conjunct 7: off the node locus
  have h7 : ∀ x : D, (∀ q : NodeLocus, q.1 ≠ x) →
      (∀ y : Qsh.presheaf.stalk x, y = 0) ∧
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        (Scheme.Modules.Hom.mapPresheaf u)) := by
    intro x hx
    constructor
    · intro y
      obtain ⟨U, hxU, s, rfl⟩ := Qsh.presheaf.exists_germ_eq y
      let S : Set D := Set.range (fun q : NodeLocus => (q.1 : D))
      have hScl : IsClosed S := hfg.2.1
      have hxS : x ∉ S := by
        rintro ⟨q, hq⟩
        exact hx q hq
      let V : D.Opens := U ⊓ ⟨Sᶜ, hScl.isOpen_compl⟩
      have hxV : x ∈ V := ⟨hxU, hxS⟩
      have hVU : V ≤ U := inf_le_left
      have hsV : Qsh.presheaf.map (homOfLE hVU).op s = 0 := by
        apply hQsh_eq_zero V
        intro q
        have hqnot : q.1 ∉ V := fun hmem => hmem.2 ⟨q, rfl⟩
        exact (D.subsingleton_skyscraperResidueField q.1 hqnot).elim _ _
      rw [← Qsh.presheaf.germ_res_apply (homOfLE hVU) x hxV s, hsV, map_zero]
    · have hxsmooth : x ∈ rho.smoothLocus := by
        have hcompl : (Set.range (fun q : NodeLocus => (q.1 : D)))ᶜ = (rho.smoothLocus : Set D) :=
          hfg.2.2.1
        have hxnot : x ∈ (Set.range (fun q : NodeLocus => (q.1 : D)))ᶜ := by
          rintro ⟨q, hq⟩
          exact hx q hq
        rw [hcompl] at hxnot
        exact hxnot
      have hiso : IsIso (morphismRestrict nu rho.smoothLocus) := hiso_smooth
      have hu_app_bij : ∀ (V : D.Opens), V ≤ rho.smoothLocus → Function.Bijective (uMod.app V) := by
        intro V hV
        let V' : rho.smoothLocus.toScheme.Opens := rho.smoothLocus.ι ⁻¹ᵁ V
        have hres_iso : IsIso ((morphismRestrict nu rho.smoothLocus).app V') :=
          Scheme.Hom.isIso_app (morphismRestrict nu rho.smoothLocus) V'
            (by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
        have hVeq : rho.smoothLocus.ι ''ᵁ V' = V := by
          ext y
          exact ⟨fun ⟨⟨_, _⟩, hzy, hEq⟩ => by
              have hEq' : _ = y := hEq
              exact hEq' ▸ hzy,
            fun hy => ⟨⟨y, hV hy⟩, hy, rfl⟩⟩
        have hpreVeq : (nu ⁻¹ᵁ rho.smoothLocus).ι ''ᵁ ((morphismRestrict nu rho.smoothLocus) ⁻¹ᵁ V') =
            nu ⁻¹ᵁ V := by
          have hsq : (nu ⁻¹ᵁ rho.smoothLocus).ι ≫ nu =
              morphismRestrict nu rho.smoothLocus ≫ rho.smoothLocus.ι :=
            (morphismRestrict_ι nu rho.smoothLocus).symm
          ext z
          constructor
          · rintro ⟨⟨w, hw⟩, hmem, hEq⟩
            have hEq' : w = z := hEq
            subst hEq'
            change nu w ∈ V
            have : rho.smoothLocus.ι ((morphismRestrict nu rho.smoothLocus) ⟨w, hw⟩) ∈ V := hmem
            rwa [← Scheme.Hom.comp_apply, ← hsq] at this
          · intro hz
            refine ⟨⟨z, hV hz⟩, ?_, rfl⟩
            change rho.smoothLocus.ι ((morphismRestrict nu rho.smoothLocus) ⟨z, hV hz⟩) ∈ V
            rw [← Scheme.Hom.comp_apply, ← hsq]
            exact hz
        have hnu_iso : IsIso (nu.app V) := by
          have h1 := morphismRestrict_app' nu rho.smoothLocus V'
          have h2 : nu.appLE (rho.smoothLocus.ι ''ᵁ V')
                ((nu ⁻¹ᵁ rho.smoothLocus).ι ''ᵁ ((morphismRestrict nu rho.smoothLocus) ⁻¹ᵁ V'))
                (by rw [hVeq, hpreVeq]) =
              D.presheaf.map (eqToHom hVeq.symm).op ≫ nu.app V ≫
                Dtilde.presheaf.map (eqToHom hpreVeq).op := by
            rw [Scheme.Hom.appLE, nu.naturality_assoc, ← Functor.map_comp]
            exact congrArg (nu.app _ ≫ Dtilde.presheaf.map ·) (Subsingleton.elim _ _)
          have hcomp_iso : IsIso (D.presheaf.map (eqToHom hVeq.symm).op ≫ nu.app V ≫
              Dtilde.presheaf.map (eqToHom hpreVeq).op) := by
            rw [← h2, ← h1]
            exact hres_iso
          have : IsIso (nu.app V ≫ Dtilde.presheaf.map (eqToHom hpreVeq).op) :=
            IsIso.of_isIso_comp_left (D.presheaf.map (eqToHom hVeq.symm).op) _
          exact IsIso.of_isIso_comp_right (nu.app V) (Dtilde.presheaf.map (eqToHom hpreVeq).op)
        exact (asIso (nu.app V)).commRingCatIsoToRingEquiv.bijective
      rw [ConcreteCategory.isIso_iff_bijective]
      constructor
      · intro a b hab
        obtain ⟨U, hxU, s, rfl⟩ := unitMod.presheaf.exists_germ_eq a
        obtain ⟨W, hxW, t, rfl⟩ := unitMod.presheaf.exists_germ_eq b
        rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
          TopCat.Presheaf.stalkFunctor_map_germ_apply] at hab
        obtain ⟨V, hxV, iU, iW, heq⟩ := source.presheaf.germ_eq x hxU hxW (uMod.app U s) (uMod.app W t) hab
        let V' : D.Opens := V ⊓ rho.smoothLocus
        have hxV' : x ∈ V' := ⟨hxV, hxsmooth⟩
        have hV'V : V' ≤ V := inf_le_left
        have hV'sm : V' ≤ rho.smoothLocus := inf_le_right
        have heq' : uMod.app V' (unitMod.presheaf.map (homOfLE (hV'V.trans iU.le)).op s) =
            uMod.app V' (unitMod.presheaf.map (homOfLE (hV'V.trans iW.le)).op t) := by
          have h1 := ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf uMod).naturality (homOfLE (hV'V.trans iU.le)).op) s
          have h2 := ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf uMod).naturality (homOfLE (hV'V.trans iW.le)).op) t
          change uMod.app V' (unitMod.presheaf.map (homOfLE (hV'V.trans iU.le)).op s) =
            source.presheaf.map (homOfLE (hV'V.trans iU.le)).op (uMod.app U s) at h1
          change uMod.app V' (unitMod.presheaf.map (homOfLE (hV'V.trans iW.le)).op t) =
            source.presheaf.map (homOfLE (hV'V.trans iW.le)).op (uMod.app W t) at h2
          rw [h1, h2]
          have hUcomp : iU.op ≫ (homOfLE hV'V).op = (homOfLE (hV'V.trans iU.le)).op :=
            Subsingleton.elim _ _
          have hWcomp : iW.op ≫ (homOfLE hV'V).op = (homOfLE (hV'V.trans iW.le)).op :=
            Subsingleton.elim _ _
          rw [← hUcomp, ← hWcomp, Functor.map_comp, Functor.map_comp]
          exact congrArg (source.presheaf.map (homOfLE hV'V).op) heq
        have hst := (hu_app_bij V' hV'sm).1 heq'
        rw [← unitMod.presheaf.germ_res_apply (homOfLE (hV'V.trans iU.le)) x hxV' s,
          ← unitMod.presheaf.germ_res_apply (homOfLE (hV'V.trans iW.le)) x hxV' t,
          hst]
      · intro y
        obtain ⟨U, hxU, s, rfl⟩ := source.presheaf.exists_germ_eq y
        let V : D.Opens := U ⊓ rho.smoothLocus
        have hxV : x ∈ V := ⟨hxU, hxsmooth⟩
        have hVU : V ≤ U := inf_le_left
        have hVsm : V ≤ rho.smoothLocus := inf_le_right
        obtain ⟨a, ha⟩ := (hu_app_bij V hVsm).2 (source.presheaf.map (homOfLE hVU).op s)
        refine ⟨unitMod.presheaf.germ V x hxV a, ?_⟩
        rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
        change source.presheaf.germ V x hxV (uMod.app V a) = source.presheaf.germ U x hxU s
        rw [ha, source.presheaf.germ_res_apply (homOfLE hVU) x hxV s]
  -- Conjunct 5: stalk exactness at every point x : D
  have h5 : ∀ x : D,
      Function.Injective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
            (Scheme.Modules.Hom.mapPresheaf u)) ∧
        AddMonoidHom.ker
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf δ)).hom =
          AddMonoidHom.range
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf u)).hom ∧
        Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
            (Scheme.Modules.Hom.mapPresheaf δ)) := by
    intro x
    by_cases hxnode : ∃ q : NodeLocus, q.1 = x
    · obtain ⟨q, rfl⟩ := hxnode
      obtain ⟨φ, hφ_germ, hφ_bij⟩ := h6_phi q
      have hbranches := two_branches_and_residue_maps k D rho q
      have hrne : (e q 0).1 ≠ (e q 1).1 := fun h =>
        Fin.zero_ne_one ((e q).injective (Subtype.ext h))
      exact stalk_exactness_at_node k D rho g rfl q (e q 0).1 (e q 1).1
        (e q 0).2 (e q 1).2 hrne (hbranches.2.2 (e q 0)).1
        (RingEquiv.ofBijective (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom)
          ((Function.Bijective.of_comp_iff
            (((D.residueFieldCongr (e q 0).2).inv ≫ nu.residueFieldMap (e q 0).1).hom)
            hbranches.1).mp (hbranches.2.2 (e q 0)).2.1))
        (RingEquiv.ofBijective (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom)
          ((Function.Bijective.of_comp_iff
            (((D.residueFieldCongr (e q 1).2).inv ≫ nu.residueFieldMap (e q 1).1).hom)
            hbranches.1).mp (hbranches.2.2 (e q 1)).2.1))
        (fun _ => rfl) (fun _ => rfl) Qsh δ φ hφ_bij (h6_δ q φ hφ_germ)
    · -- Off the node locus: Qsh_x = 0 and u_x is an isomorphism
      push Not at hxnode
      have ⟨hQzero, huIso⟩ := h7 x hxnode
      have huBij : Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (Scheme.Modules.Hom.mapPresheaf u)) :=
        (ConcreteCategory.isIso_iff_bijective _).mp huIso
      refine ⟨huBij.1, ?_, fun y => ⟨0, by rw [map_zero]; exact (hQzero y).symm⟩⟩
      ext b
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
      exact ⟨fun _ => huBij.2 b, fun _ => hQzero _⟩
  exact ⟨h1, h2, h3, h4, h5, fun q => ⟨fun _ => rfl, fun _ => rfl, h6_phi q, h6_uniq q, h6_δ q⟩, h7⟩

end

end HodgeAtoms
