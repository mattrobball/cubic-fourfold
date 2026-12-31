module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.adapted_cover.cochain_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.derived_cech_class_eq_delta_of_cech_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.degree_zero_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.pullback_cech_local_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_lift_of_injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_pair_value

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

/-- Pullback of a derived Čech class along a morphism of algebraic spaces: for any
morphism `c`, abelian sheaves `F₂` and `F₁`, a map `φ : c⁻¹F₂ ⟶ F₁`, pseudo-torsors
`P₂` and `P₁` under them, and a natural equivariant map `ρ` between their section
sheaves on the square category of `c`, the derived Čech class of `P₁` over a covering
family of squares with the sections obtained from sections of `P₂` over a cover of
`X₂` equals the image under `H¹(φ)` of the cohomology pullback of the derived Čech
class of `P₂`. -/
theorem etaleChartDerivedCechClassPullback
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    {F₂ : Sheaf (Et X₂) AddCommGrpCat.{u + 1}} {F₁ : Sheaf (Et X₁) AddCommGrpCat.{u + 1}}
    [((etaleChartAbelianPullbackData X₁ X₂ c).inverseImage).Additive]
    [PreservesFiniteLimits (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage]
    [PreservesFiniteColimits (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage]
    [HasExt.{u + 1} (Sheaf (Et X₁) AddCommGrpCat.{u + 1})]
    [HasExt.{u + 1} (Sheaf (Et X₂) AddCommGrpCat.{u + 1})]
    (κ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj
        ((constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≅
      ((constantSheaf (Et X₁) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))))
    (hκ : etaleChartIntegerUnitTarget X₁ X₂ c ≫
        (etaleChartAbelianPullbackData X₁ X₂ c).chartUnit
          ((constantSheaf (Et X₂) AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        Functor.whiskerLeft (inverseImageSquareCategory X₁ X₂ c).2.1.op κ.hom.hom =
      etaleChartIntegerUnitSource X₁ X₂ c)
    (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj F₂ ⟶ F₁)
    (P₂ : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf (Et X₂)).obj F₂))
    (P₁ : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf (Et X₁)).obj F₁))
    {κidx ι₂ : Type (u + 1)}
    (W : κidx → (inverseImageSquareCategory X₁ X₂ c).1)
    (U₂ : ι₂ → Charts X₂)
    (hU₂ : (Et X₂).CoversTop U₂)
    (hW : (Et X₁).CoversTop (fun k => ((inverseImageSquareCategory X₁ X₂ c).2.1).obj (W k)))
    (β : κidx → ι₂)
    (τ : ∀ k, ((inverseImageSquareCategory X₁ X₂ c).2.2).obj (W k) ⟶ U₂ (β k))
    (s₂ : ∀ i, P₂.sheaf.obj.obj (op (U₂ i)))
    (rho : ∀ w : (inverseImageSquareCategory X₁ X₂ c).1,
      P₂.sheaf.obj.obj (op (((inverseImageSquareCategory X₁ X₂ c).2.2).obj w)) →
        P₁.sheaf.obj.obj (op (((inverseImageSquareCategory X₁ X₂ c).2.1).obj w)))
    (hrho_nat : ∀ {w w' : (inverseImageSquareCategory X₁ X₂ c).1} (m : w ⟶ w')
      (x : P₂.sheaf.obj.obj (op (((inverseImageSquareCategory X₁ X₂ c).2.2).obj w'))),
      rho w (P₂.sheaf.obj.map (((inverseImageSquareCategory X₁ X₂ c).2.2).map m).op x) =
        P₁.sheaf.obj.map (((inverseImageSquareCategory X₁ X₂ c).2.1).map m).op (rho w' x))
    (hrho_smul : ∀ (w : (inverseImageSquareCategory X₁ X₂ c).1)
      (a : F₂.obj.obj (op (((inverseImageSquareCategory X₁ X₂ c).2.2).obj w)))
      (x : P₂.sheaf.obj.obj (op (((inverseImageSquareCategory X₁ X₂ c).2.2).obj w))),
      rho w ((abelianSheafToGrpSheafObjEquiv F₂
          (op (((inverseImageSquareCategory X₁ X₂ c).2.2).obj w)) (.ofAdd a)) • x) =
        (abelianSheafToGrpSheafObjEquiv F₁
          (op (((inverseImageSquareCategory X₁ X₂ c).2.1).obj w))
          (.ofAdd (φ.hom.app (op (((inverseImageSquareCategory X₁ X₂ c).2.1).obj w))
            (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app (op w) a)))) •
          rho w x) :
    letI : HasFiniteProducts (WithTerminal (Charts X₁)) :=
      schemeObjectSite_withTerminal_hasFiniteProducts X₁
    letI : HasFiniteProducts (WithTerminal (Charts X₂)) :=
      schemeObjectSite_withTerminal_hasFiniteProducts X₂
    HodgeAtoms.PseudoTorsor.derivedCechClass.{u + 1, 0, u + 1, u + 1} P₁
        (fun k => ((inverseImageSquareCategory X₁ X₂ c).2.1).obj (W k)) hW
        (fun k => rho (W k) (P₂.sheaf.obj.map (τ k).op (s₂ (β k)))) =
      Sheaf.H.map φ 1
        (Sheaf.H.pullback (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage κ.inv F₂ 1
          (HodgeAtoms.PseudoTorsor.derivedCechClass.{u + 1, 0, u + 1, u + 1} P₂ U₂ hU₂ s₂)) := by
  classical
  haveI : HasFiniteProducts (WithTerminal (Charts X₁)) :=
    schemeObjectSite_withTerminal_hasFiniteProducts X₁
  haveI : HasFiniteProducts (WithTerminal (Charts X₂)) :=
    schemeObjectSite_withTerminal_hasFiniteProducts X₂
  let cInv := (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage
  let p₁ := (inverseImageSquareCategory X₁ X₂ c).2.1
  choose Wb hb₁ Qb hb₂ m0 m1 tb hm0 hm1 ht0 ht1 using
    fun b : Fin 2 → κidx => exists_adapted_cover_overlap_square c W U₂ β τ b
  obtain ⟨res0, res1, hres0form, hres1form, hresd, hresnat⟩ :=
    exists_adapted_cochainRestriction (X₁ := X₁) (X₂ := X₂) c
      (U₂ := U₂) (W := W) (τ := β) (t := τ)
      (Wb := Wb) (hb₁ := hb₁) (Qb := Qb) (hb₂ := hb₂)
      (m₀ := m0) (m₁ := m1) (tb := tb)
      (hm₀ := hm0) (hm₁ := hm1) (ht₀ := ht0) (ht₁ := ht1)
  -- Injective presentations for the two coefficient sheaves.
  let pres₂ : InjectivePresentation F₂ :=
    Classical.choice (EnoughInjectives.presentation F₂)
  let I₂ := pres₂.J
  let j₂ : F₂ ⟶ I₂ := pres₂.f
  haveI : Injective I₂ := pres₂.injective
  haveI : Mono j₂ := pres₂.mono
  let Q₂ := cokernel j₂
  let S₂ : ShortComplex (Sheaf (Et X₂) AddCommGrpCat.{u + 1}) :=
    ShortComplex.mk j₂ (cokernel.π j₂) (cokernel.condition j₂)
  have hS₂ : S₂.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact ShortComplex.exact_cokernel j₂
    · infer_instance
    · infer_instance
  let pres₁ : InjectivePresentation F₁ :=
    Classical.choice (EnoughInjectives.presentation F₁)
  let I₁ := pres₁.J
  let j₁ : F₁ ⟶ I₁ := pres₁.f
  haveI : Injective I₁ := pres₁.injective
  haveI : Mono j₁ := pres₁.mono
  let Q₁ := cokernel j₁
  let S₁ : ShortComplex (Sheaf (Et X₁) AddCommGrpCat.{u + 1}) :=
    ShortComplex.mk j₁ (cokernel.π j₁) (cokernel.condition j₁)
  have hS₁ : S₁.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · exact ShortComplex.exact_cokernel j₁
    · infer_instance
    · infer_instance
  -- A morphism of short exact sequences `cInv S₂ -> S₁` extending `φ`.
  have hS₂c : (S₂.map cInv).ShortExact := hS₂.map_of_exact cInv
  haveI : Mono (cInv.map j₂) := hS₂c.mono_f
  let τ₂ : cInv.obj I₂ ⟶ I₁ :=
    CategoryTheory.Injective.factorThru (φ ≫ j₁) (cInv.map j₂)
  have hτ₂ : cInv.map j₂ ≫ τ₂ = φ ≫ j₁ :=
    CategoryTheory.Injective.comp_factorThru (φ ≫ j₁) (cInv.map j₂)
  haveI : PreservesColimit (parallelPair j₂ 0) cInv := inferInstance
  let eQ := CategoryTheory.Limits.PreservesCokernel.iso cInv j₂
  have hzero : cInv.map j₂ ≫ (τ₂ ≫ S₁.g) = 0 := by
    rw [← Category.assoc, hτ₂]
    rw [Category.assoc, S₁.zero]
    simp
  let τ₃ : cInv.obj Q₂ ⟶ Q₁ :=
    eQ.hom ≫ cokernel.desc (cInv.map j₂) (τ₂ ≫ S₁.g) hzero
  have hτ₃ : cInv.map S₂.g ≫ τ₃ = τ₂ ≫ S₁.g := by
    dsimp only [τ₃]
    rw [← Category.assoc]
    have h1 : cInv.map S₂.g ≫ eQ.hom = cokernel.π (cInv.map j₂) := by
      have hcomp : cokernel.π (cInv.map j₂) ≫ eQ.inv = cInv.map S₂.g := by
        rw [show eQ.inv = CategoryTheory.Limits.cokernelComparison j₂ cInv from
          CategoryTheory.Limits.PreservesCokernel.iso_inv cInv j₂]
        exact CategoryTheory.Limits.π_comp_cokernelComparison j₂ cInv
      rw [← hcomp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h1, cokernel.π_desc]
  let ψ : S₂.map cInv ⟶ S₁ :=
    ShortComplex.homMk φ τ₂ τ₃ hτ₂.symm hτ₃.symm
  let U₂' := WithTerminal.incl.obj ∘ U₂
  let W₁ : κidx → Charts X₁ := fun k => p₁.obj (W k)
  let W₁' := WithTerminal.incl.obj ∘ W₁
  let s₁ : ∀ k, P₁.sheaf.obj.obj (op (W₁ k)) := fun k =>
    rho (W k) (P₂.sheaf.obj.map (τ k).op (s₂ (β k)))
  -- The class on `X₂` as a connecting map of an injective presentation.
  obtain ⟨t₂, ht₂⟩ :=
    HodgeAtoms.PseudoTorsor.exists_withTerminal_cech_coboundary_of_injective.{0, u + 1, u + 1}
      (S := S₂) (J := Et X₂) U₂ P₂ s₂
  obtain ⟨qΓ₂, hqΓ₂⟩ :=
    HodgeAtoms.Stack.exists_glue_of_cech_lift.{0, u + 1, u + 1}
      (J := Et X₂) (U := U₂) (hU := hU₂) (S := S₂) (P := P₂) (s := s₂) (t := t₂) (ht := ht₂)
  let D₂ : Sheaf.H S₂.X₃ 0 := (HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} S₂.X₃).symm qΓ₂
  have hclass₂ : HodgeAtoms.PseudoTorsor.derivedCechClass.{u + 1, 0, u + 1, u + 1} P₂ U₂ hU₂ s₂ =
      Sheaf.H.δ hS₂ 0 1 rfl D₂ := by
    exact HodgeAtoms.PseudoTorsor.derivedCechClass_eq_delta_of_cech_lift.{u + 1, 0, u + 1, u + 1}
      hS₂ U₂ hU₂ P₂ s₂ (InjectiveResolution.of S₂.X₃) t₂ ht₂ qΓ₂ hqΓ₂
  -- Transport the Čech lift to the adapted cover of `X₁`.
  let t₁ : ((cechComplexFunctor W₁').obj
      (HodgeAtoms.siteCechPresheaf.obj S₁.X₂)).X 0 :=
    ((cechComplexFunctor W₁').map
      (HodgeAtoms.siteCechPresheaf.map ψ.τ₂)).f 0 (res0 S₂.X₂ t₂)
  have ht₁ : ((cechComplexFunctor W₁').obj
        (HodgeAtoms.siteCechPresheaf.obj S₁.X₂)).d 0 1 t₁ =
      ((cechComplexFunctor W₁').map
          (HodgeAtoms.siteCechPresheaf.map S₁.f)).f 1
        ((P₁.withTerminal S₁.X₁).sectionDifferenceCechCochain W₁' s₁) := by
    let δ₂coch : ((cechComplexFunctor U₂').obj
        (HodgeAtoms.siteCechPresheaf.obj S₂.X₁)).X 1 :=
      (P₂.withTerminal S₂.X₁).sectionDifferenceCechCochain U₂' s₂
    have hd₁ : ((cechComplexFunctor W₁').obj
          (HodgeAtoms.siteCechPresheaf.obj S₁.X₂)).d 0 1 t₁ =
        ((cechComplexFunctor W₁').map
            (HodgeAtoms.siteCechPresheaf.map S₁.f)).f 1
          (((cechComplexFunctor W₁').map
              (HodgeAtoms.siteCechPresheaf.map φ)).f 1 (res1 S₂.X₁ δ₂coch)) := by
      let φc := (cechComplexFunctor W₁').map (HodgeAtoms.siteCechPresheaf.map ψ.τ₂)
      have hcomm := HomologicalComplex.Hom.comm φc 0 1
      have h1 : ((cechComplexFunctor W₁').obj
            (HodgeAtoms.siteCechPresheaf.obj S₁.X₂)).d 0 1 t₁ =
          φc.f 1
            (((cechComplexFunctor W₁').obj
                (HodgeAtoms.siteCechPresheaf.obj (cInv.obj S₂.X₂))).d 0 1
              (res0 S₂.X₂ t₂)) := by
        exact ConcreteCategory.congr_hom hcomm (res0 S₂.X₂ t₂)
      rw [h1, ← hresd S₂.X₂ t₂, ht₂, hresnat S₂.f δ₂coch]
      have hτ₂' : cInv.map S₂.f ≫ ψ.τ₂ = φ ≫ S₁.f := by
        change cInv.map j₂ ≫ τ₂ = φ ≫ j₁
        exact hτ₂
      have hsite : HodgeAtoms.siteCechPresheaf.map (cInv.map S₂.f) ≫
            HodgeAtoms.siteCechPresheaf.map ψ.τ₂ =
          HodgeAtoms.siteCechPresheaf.map (φ ≫ S₁.f) := by
        rw [← Functor.map_comp, hτ₂', Functor.map_comp]
      have hfun : φc.f 1
            (((cechComplexFunctor W₁').map
                (HodgeAtoms.siteCechPresheaf.map (cInv.map S₂.f))).f 1
              (res1 S₂.X₁ δ₂coch)) =
          ((cechComplexFunctor W₁').map
            (HodgeAtoms.siteCechPresheaf.map (φ ≫ S₁.f))).f 1
            (res1 S₂.X₁ δ₂coch) := by
        rw [← hsite]
        have hcomp := Functor.map_comp (cechComplexFunctor W₁')
          (HodgeAtoms.siteCechPresheaf.map (cInv.map S₂.f))
          (HodgeAtoms.siteCechPresheaf.map ψ.τ₂)
        rw [hcomp, HomologicalComplex.comp_f]
        rfl
      have hsiteφ : HodgeAtoms.siteCechPresheaf.map (φ ≫ S₁.f) =
          HodgeAtoms.siteCechPresheaf.map φ ≫ HodgeAtoms.siteCechPresheaf.map S₁.f :=
        Functor.map_comp _ _ _
      have houter := Functor.map_comp (cechComplexFunctor W₁')
        (HodgeAtoms.siteCechPresheaf.map φ) (HodgeAtoms.siteCechPresheaf.map S₁.f)
      rw [hfun, hsiteφ, houter, HomologicalComplex.comp_f]
      rfl
    have hδtransport :
        ((cechComplexFunctor W₁').map (HodgeAtoms.siteCechPresheaf.map φ)).f 1
          (res1 S₂.X₁ δ₂coch) =
        (P₁.withTerminal S₁.X₁).sectionDifferenceCechCochain W₁' s₁ := by
      let p₂ := (inverseImageSquareCategory X₁ X₂ c).2.2
      let A₁ := siteCechPresheaf.obj F₁
      let A₂ := siteCechPresheaf.obj F₂
      have hext {ι : Type (u+1)} (G : ι → AddCommGrpCat.{u+1})
          {x y : ↑(∏ᶜ G)} (h : ∀ b, Pi.π G b x = Pi.π G b y) : x = y := by
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
        refine Pi.hom_ext _ _ fun b => ?_
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
        rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
          AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]
      apply hext (fun b : Fin 2 → κidx => A₁.obj (op (∏ᶜ fun j => W₁' (b j))))
      intro b
      let f₁ := eqToHom (hb₁ b)
      let f₂ := WithTerminal.incl.map (tb b) ≫ eqToHom (hb₂ b)
      let z := A₂.map f₂.op (Pi.π (fun a : Fin 2 → ι₂ =>
        A₂.obj (op (∏ᶜ fun j => U₂' (a j)))) (β ∘ b) δ₂coch)
      have hz := (P₂.difference_on_chart_iff U₂ s₂ (β ∘ b) f₂
        (p₂.map (m0 b) ≫ τ (b 0)) (p₂.map (m1 b) ≫ τ (b 1))
        (by unfold f₂; rw [Category.assoc]; exact ht0 b)
        (by unfold f₂; rw [Category.assoc]; exact ht1 b) z).mp rfl
      dsimp only [Function.comp_apply] at hz
      rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at hz
      have hact := congrArg (rho (Wb b)) hz
      erw [hrho_smul (Wb b) z, hrho_nat (m0 b), hrho_nat (m1 b)] at hact
      have hval := (P₁.difference_on_chart_iff W₁ s₁ b f₁
        (p₁.map (m0 b)) (p₁.map (m1 b)) (hm0 b).symm (hm1 b).symm
        (φ.hom.app (op (p₁.obj (Wb b)))
          (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit F₂).app (op (Wb b)) z))).mpr hact
      apply (ConcreteCategory.bijective_of_isIso (A₁.map f₁.op)).injective
      have hmap := map_cochain_chart_value φ W₁ 1 b f₁ (res1 F₂ δ₂coch)
      refine hmap.trans (Eq.trans ?_ hval.symm)
      apply congrArg (φ.hom.app (op (p₁.obj (Wb b))))
      have hr := hres1form F₂ δ₂coch b
      unfold f₁
      erw [hr, ← Functor.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl,
        op_id, CategoryTheory.Functor.map_id_apply]
    rw [hd₁, hδtransport]
  obtain ⟨qΓ₁, hqΓ₁⟩ :=
    HodgeAtoms.Stack.exists_glue_of_cech_lift.{0, u + 1, u + 1}
      (J := Et X₁) (U := W₁) (hU := hW) (S := S₁) (P := P₁) (s := s₁) (t := t₁) (ht := ht₁)
  let D₁ : Sheaf.H S₁.X₃ 0 := (HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} S₁.X₃).symm qΓ₁
  have hclass₁ : HodgeAtoms.PseudoTorsor.derivedCechClass.{u + 1, 0, u + 1, u + 1} P₁ W₁ hW s₁ =
      Sheaf.H.δ hS₁ 0 1 rfl D₁ := by
    exact HodgeAtoms.PseudoTorsor.derivedCechClass_eq_delta_of_cech_lift.{u + 1, 0, u + 1, u + 1}
      hS₁ W₁ hW P₁ s₁ (InjectiveResolution.of S₁.X₃) t₁ ht₁ qΓ₁ hqΓ₁
  have hδ := CategoryTheory.Sheaf.H.map_pullback_δ
    (pb := cInv) (c := κ.inv) hS₂ hS₁ ψ 0 1 rfl D₂
  have hD : Sheaf.H.map ψ.τ₃ 0
        (Sheaf.H.pullback cInv κ.inv S₂.X₃ 0 D₂) = D₁ := by
    apply (HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{u + 1, 0, u + 1, u + 1} S₁.X₃).injective
    refine gamma_ext_on_cover S₁.X₃ W₁ hW fun k => ?_
    have hD₂ : HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{u+1,0,u+1,u+1} S₂.X₃ D₂ = qΓ₂ :=
      AddEquiv.apply_symm_apply _ _
    have hD₁ : HodgeAtoms.PseudoTorsor.hZeroEquivGamma.{u+1,0,u+1,u+1} S₁.X₃ D₁ = qΓ₁ :=
      AddEquiv.apply_symm_apply _ _
    erw [hD₁, hqΓ₁ k]
    refine (hZeroEquivGamma_map_pullback_restrict c κ hκ ψ.τ₃ (W k) D₂).trans ?_
    erw [hD₂]
    have hΓ := ConcreteCategory.congr_hom (Sheaf.ΓRes_map S₂.X₃ (τ k).op) qΓ₂
    rw [ConcreteCategory.comp_apply, hqΓ₂ (β k)] at hΓ
    let f₁ := Pi.lift (fun _ : Fin 1 => 𝟙 (W₁' k))
    let f₂ := Pi.lift (fun _ : Fin 1 => 𝟙 (U₂' (β k)))
    let r := WithTerminal.incl.map (τ k) ≫ f₂
    let A := siteCechPresheaf.obj S₂.X₂
    let z := A.map r.op (Pi.π (fun b : Fin 1 → ι₂ =>
      A.obj (op (∏ᶜ fun j => U₂' (b j)))) (fun _ => β k) t₂)
    have hz : S₂.X₃.ΓRes (op ((inverseImageSquareCategory X₁ X₂ c).2.2.obj (W k))) qΓ₂ =
        S₂.g.hom.app _ z := by
      refine hΓ.symm.trans ?_
      refine Eq.trans ?_ (map_cochain_chart_value S₂.g U₂ 0 (fun _ => β k) r t₂)
      unfold r
      rw [op_comp, Functor.map_comp_apply]
      rfl
    erw [hz]
    refine Eq.trans ?_ (map_cochain_chart_value S₁.g W₁ 0 (fun _ => k) f₁ t₁).symm
    have hres := hres0form S₂.X₂ t₂ (fun _ => k)
    let D := etaleChartAbelianPullbackData X₁ X₂ c
    have hunit : (D.chartUnit S₂.X₃).app (op (W k)) (S₂.g.hom.app _ z) =
        (cInv.map S₂.g).hom.app _ ((D.chartUnit S₂.X₂).app (op (W k)) z) :=
      ConcreteCategory.congr_hom
        (congrArg (fun η => η.app (op (W k))) (D.chartUnit_natural _ _ S₂.g)) z
    have hcomm := ConcreteCategory.congr_hom
      (congrArg (fun α => α.hom.app (op (W₁ k))) hτ₃)
      ((D.chartUnit S₂.X₂).app (op (W k)) z)
    erw [hunit]
    refine hcomm.trans ?_
    apply congrArg (S₁.g.hom.app (op (W₁ k)))
    refine Eq.trans ?_ (map_cochain_chart_value ψ.τ₂ W₁ 0 (fun _ => k) f₁
      (res0 S₂.X₂ t₂)).symm
    apply congrArg (ψ.τ₂.hom.app (op (W₁ k)))
    have hi (V : WithTerminal (Charts X₂)) :
        (productUniqueIso (fun _ : Fin 1 => V)).inv = Pi.lift (fun _ : Fin 1 => 𝟙 V) := by
      refine Pi.hom_ext _ _ fun j => ?_
      rw [productUniqueIso_inv_π, Pi.lift_comp_π]; rfl
    have hf : f₁ ≫ (productUniqueIso (fun _ : Fin 1 => W₁' k)).hom = 𝟙 _ := by
      unfold f₁
      rw [productUniqueIso_hom, Pi.lift_comp_π]
    erw [hres, ← Functor.map_comp_apply, ← op_comp, hf, op_id, CategoryTheory.Functor.map_id_apply, hi]
    rfl
  refine hclass₁.trans ?_
  erw [hclass₂]
  exact (hδ.trans (congrArg (Sheaf.H.δ hS₁ 0 1 rfl) hD)).symm

end HodgeAtoms.Stack
