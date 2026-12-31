module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Preadditive.Comma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_gamma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_presentation_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy
import StacksFrontier.Algebra.Group.SurjectiveKerEq

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

theorem mapArrow_additive {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
    (H : C ⥤ D) [H.Additive] : H.mapArrow.Additive := by
  constructor
  intro X Y f g
  ext <;> simp

theorem cochainDoubleFunctor_additive (C : Type*) [Category C] [Preadditive C] [HasZeroObject C] :
    (cochainDoubleFunctor C (-1)).Additive := by
  refine ⟨fun {X Y f g} => ?_⟩
  apply HomologicalComplex.from_double_hom_ext (hi₀₁ := rfl)
  · simp only [HomologicalComplex.add_f_apply]
    simp [cochainDoubleFunctor, HomologicalComplex.mkHomFromDouble_f₀,
      Preadditive.add_comp, Preadditive.comp_add] <;> rfl
  · simp only [HomologicalComplex.add_f_apply]
    simp [cochainDoubleFunctor, HomologicalComplex.mkHomFromDouble_f₁,
      Preadditive.add_comp, Preadditive.comp_add] <;> rfl

theorem double_isZero {W : Scheme.{0}} {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (H : FiniteLocallyFreeSheaf W ⥤ C) (A : Arrow (FiniteLocallyFreeSheaf W)) (i : ℤ)
    (hi1 : i ≠ -1) (hi0 : i ≠ 0) :
    IsZero (((H.mapArrow ⋙ cochainDoubleFunctor C (-1)).obj A).X i) :=
  HomologicalComplex.isZero_double_X _ (show (ComplexShape.up ℤ).Rel (-1 : ℤ) 0 from rfl) _ hi1 hi0

theorem double_map_surjective {W : Scheme.{0}} {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] (H : FiniteLocallyFreeSheaf W ⥤ C) [H.Additive] (hH : H.FullyFaithful)
    {P P' : Arrow (FiniteLocallyFreeSheaf W)}
    (ψ : (H.mapArrow ⋙ cochainDoubleFunctor C (-1)).obj P ⟶
      (H.mapArrow ⋙ cochainDoubleFunctor C (-1)).obj P') :
    ∃ f : P ⟶ P', (H.mapArrow ⋙ cochainDoubleFunctor C (-1)).map f = ψ := by
  obtain ⟨fL, hfL⟩ := (hH.map_bijective P.left P'.left).surjective
    ((doubleIso0 H P).inv ≫ ψ.f (-1) ≫ (doubleIso0 H P').hom)
  obtain ⟨fR, hfR⟩ := (hH.map_bijective P.right P'.right).surjective
    ((doubleIso1 H P).inv ≫ ψ.f 0 ≫ (doubleIso1 H P').hom)
  have hw : fL ≫ P'.hom = P.hom ≫ fR := by
    apply (hH.map_bijective P.left P'.right).injective
    show H.map (fL ≫ P'.hom) = H.map (P.hom ≫ fR)
    rw [Functor.map_comp, Functor.map_comp, hfL, hfR, ← double_conj_d H P', ← double_conj_d H P]
    have hcomm := congrArg (fun t => (doubleIso0 H P).inv ≫ t ≫ (doubleIso1 H P').hom)
      (ψ.comm (-1) 0)
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simpa only [Category.assoc] using hcomm
  refine ⟨Arrow.homMk fL fR hw, ?_⟩
  ext i
  by_cases hi1 : i = -1
  · subst hi1
    have e1 := (double_conj_map H (Arrow.homMk fL fR hw)).1
    have e2 : (doubleIso0 H P).inv ≫ ((H.mapArrow ⋙ cochainDoubleFunctor C (-1)).map
        (Arrow.homMk fL fR hw)).f (-1) ≫ (doubleIso0 H P').hom =
        (doubleIso0 H P).inv ≫ ψ.f (-1) ≫ (doubleIso0 H P').hom := by
      rw [e1]
      exact hfL
    exact (cancel_epi (doubleIso0 H P).inv).mp ((cancel_mono (doubleIso0 H P').hom).mp
      (by simpa only [Category.assoc] using e2))
  · by_cases hi0 : i = 0
    · subst hi0
      have e1 := (double_conj_map H (Arrow.homMk fL fR hw)).2
      have e2 : (doubleIso1 H P).inv ≫ ((H.mapArrow ⋙ cochainDoubleFunctor C (-1)).map
          (Arrow.homMk fL fR hw)).f 0 ≫ (doubleIso1 H P').hom =
          (doubleIso1 H P).inv ≫ ψ.f 0 ≫ (doubleIso1 H P').hom := by
        rw [e1]
        exact hfR
      exact (cancel_epi (doubleIso1 H P).inv).mp ((cancel_mono (doubleIso1 H P').hom).mp
        (by simpa only [Category.assoc] using e2))
    · exact (double_isZero H P i hi1 hi0).eq_of_src _ _

theorem double_homotopy_iff {W : Scheme.{0}} {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] (H : FiniteLocallyFreeSheaf W ⥤ C) [H.Additive] (hH : H.FullyFaithful)
    {P P' : Arrow (FiniteLocallyFreeSheaf W)} (f g : P ⟶ P') :
    Nonempty (Homotopy ((H.mapArrow ⋙ cochainDoubleFunctor C (-1)).map f)
      ((H.mapArrow ⋙ cochainDoubleFunctor C (-1)).map g)) ↔
    ∃ s : P.right ⟶ P'.left, f.right = s ≫ P'.hom + g.right ∧ f.left = P.hom ≫ s + g.left := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨s, hs⟩ := (hH.map_bijective P.right P'.left).surjective
      ((doubleIso1 H P).inv ≫ h.hom 0 (-1) ≫ (doubleIso0 H P').hom)
    exact ⟨s,
      double_homotopy_comm0 (H.mapArrow ⋙ cochainDoubleFunctor C (-1)) H (doubleIso0 H)
        (doubleIso1 H) (double_conj_d H) (double_conj_map H) (double_isZero H) hH h s hs,
      double_homotopy_comm1 (H.mapArrow ⋙ cochainDoubleFunctor C (-1)) H (doubleIso0 H)
        (doubleIso1 H) (double_conj_d H) (double_conj_map H) (double_isZero H) hH h s hs⟩
  · rintro ⟨s, h0, h1⟩
    exact ⟨double_homotopy_mk (H.mapArrow ⋙ cochainDoubleFunctor C (-1)) H (doubleIso0 H)
      (doubleIso1 H) (double_conj_d H) (double_conj_map H) (double_isZero H) s h0 h1⟩

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- The affine comparison package for two-term presentations transported through an
equivalence `Φ` to the small etale modules of an affine scheme, when the transported
realizations are finite locally free and fully faithful. -/
theorem affineClause_of_etaleTransport
    {W : Scheme.{0}} [IsAffine W]
    {B : Type 2} [Category.{1} B] [Abelian B] [HasDerivedCategory.{1} B]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (EtaleRing(W)))]
    (G : FiniteLocallyFreeSheaf W ⥤ B) [G.Additive]
    (Φ : B ⥤ SheafOfModules.{1} (EtaleRing(W))) [Φ.Additive] [Φ.IsEquivalence]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (hΦFLF : ∀ M : FiniteLocallyFreeSheaf W,
      SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (Φ.obj (G.obj M)))
    (hΨFF : (G ⋙ Φ).FullyFaithful)
    (E : DerivedCategory.{1} B) (P P' : Arrow (FiniteLocallyFreeSheaf W))
    (ι : ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).obj P ≅ E)
    (ι' : ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).obj P' ≅ E) :
    let underlying := (Scheme.Modules.isFiniteLocallyFree W).ι
    let Pc := underlying.mapArrow ⋙ cochainDoubleFunctor W.Modules (-1)
    let U : W.Opensᵒᵖ := op ⊤
    let RΓ := W.ringCatSheaf.obj.obj U
    let Γ : FiniteLocallyFreeSheaf W ⥤ ModuleCat.{0} RΓ :=
      underlying ⋙ Scheme.Modules.toPresheafOfModules W ⋙
        PresheafOfModules.evaluation W.ringCatSheaf.obj U
    let Γc := Γ.mapArrow ⋙ cochainDoubleFunctor (ModuleCat.{0} RΓ) (-1)
    let qΓ := HomotopyCategory.quotient (ModuleCat.{0} RΓ) (ComplexShape.up ℤ)
    let Q := (G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q
    let lifts (f : P ⟶ P') := Q.map f ≫ ι'.hom = ι.hom
    (∀ M : FiniteLocallyFreeSheaf W,
      Module.Finite RΓ (Γ.obj M) ∧ Module.Projective RΓ (Γ.obj M)) ∧
    (∃ e : (Q.obj P ⟶ Q.obj P') ≃+
        (qΓ.obj (Γc.obj P) ⟶ qΓ.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = qΓ.map (Γc.map f)) ∧
    (∃ f : P ⟶ P', lifts f) ∧
    (∀ f : P ⟶ P', lifts f →
      ∃ e : HomotopyEquiv (Pc.obj P) (Pc.obj P'), e.hom = Pc.map f) ∧
    (∀ f g : P ⟶ P', lifts f → lifts g → Nonempty (Homotopy (Pc.map f) (Pc.map g))) := by
  haveI : (G.mapArrow).Additive := mapArrow_additive G
  haveI : (cochainDoubleFunctor B (-1)).Additive := cochainDoubleFunctor_additive B
  haveI hQadd : ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).Additive :=
    inferInstance
  have hFF : G.FullyFaithful := by
    haveI : G.Faithful := ⟨fun hfg => (hΨFF.map_bijective _ _).injective (congrArg Φ.map hfg)⟩
    haveI : G.Full := by
      refine ⟨fun {M N} u => ?_⟩
      obtain ⟨f, hf⟩ := (hΨFF.map_bijective M N).surjective (Φ.map u)
      exact ⟨f, (Φ.asEquivalence.fullyFaithfulFunctor.map_bijective _ _).injective hf⟩
    exact Functor.FullyFaithful.ofFullyFaithful G
  let ΦC := Φ.mapHomologicalComplex (ComplexShape.up ℤ)
  have hPzeroΦ : ∀ (A : Arrow (FiniteLocallyFreeSheaf W)) (i : ℤ), i ≠ -1 → i ≠ 0 →
      IsZero ((ΦC.obj ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)).obj A)).X i) := by
    intro A i hi1 hi0
    exact Φ.map_isZero (double_isZero G A i hi1 hi0)
  have hFreeΦ : ∀ (A : Arrow (FiniteLocallyFreeSheaf W)) (i : ℤ), i = -1 ∨ i = 0 →
      SheafOfModules.isFiniteLocallyFree (EtaleRing(W))
        ((ΦC.obj ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)).obj A)).X i) := by
    intro A i hi
    rcases hi with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (EtaleRing(W))).prop_of_iso
        (Φ.mapIso (doubleIso0 G A)).symm (hΦFLF A.left)
    · exact (SheafOfModules.isFiniteLocallyFree (EtaleRing(W))).prop_of_iso
        (Φ.mapIso (doubleIso1 G A)).symm (hΦFLF A.right)
  obtain ⟨-, hEtReal, hEtHom, hEtIso⟩ := affineEtalePresentationHomotopy W
    (ΦC.obj ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)).obj P))
    (ΦC.obj ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)).obj P'))
    (hPzeroΦ P) (hPzeroΦ P') (hFreeΦ P) (hFreeΦ P')
  obtain ⟨hReal, hIso, hHom⟩ := affineClauseBullets G Φ hFF hΨFF hΦFLF P P'
    hEtReal hEtHom hEtIso
  intro underlying Pc U RΓ Γ Γc qΓ Q lifts
  haveI hforgetAdd : (Scheme.Modules.toPresheafOfModules W).Additive :=
    inferInstanceAs ((SheafOfModules.forget W.ringCatSheaf).Additive)
  haveI hΓadd : Γ.Additive := by
    change ((Scheme.Modules.isFiniteLocallyFree W).ι ⋙ Scheme.Modules.toPresheafOfModules W ⋙
      PresheafOfModules.evaluation W.ringCatSheaf.obj (op ⊤)).Additive
    infer_instance
  haveI : Γ.mapArrow.Additive := mapArrow_additive Γ
  haveI : (cochainDoubleFunctor (ModuleCat.{0} RΓ) (-1)).Additive :=
    cochainDoubleFunctor_additive _
  haveI hΓcAdd : (Γc ⋙ qΓ).Additive := by
    change (Γ.mapArrow ⋙ cochainDoubleFunctor (ModuleCat.{0} RΓ) (-1) ⋙
      HomotopyCategory.quotient (ModuleCat.{0} RΓ) (ComplexShape.up ℤ)).Additive
    infer_instance
  haveI hunderAdd : underlying.Additive := by
    change (Scheme.Modules.isFiniteLocallyFree W).ι.Additive
    infer_instance
  have hΓff : Γ.FullyFaithful := by
    haveI : Γ.Full := ⟨fun {M N} => (zariskiGamma_bijective W M N).2⟩
    haveI : Γ.Faithful := ⟨fun {M N} => (zariskiGamma_bijective W M N).1⟩
    exact Functor.FullyFaithful.ofFullyFaithful Γ
  have hunderFF : underlying.FullyFaithful := ObjectProperty.fullyFaithfulι _
  have hBij : ∃ e : (Q.obj P ⟶ Q.obj P') ≃+
        (qΓ.obj (Γc.obj P) ⟶ qΓ.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = qΓ.map (Γc.map f) := by
    have hS : Function.Surjective
        (((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).mapAddHom
          (X := P) (Y := P')) := by
      intro a
      obtain ⟨f, hf⟩ := hReal a
      exact ⟨f, hf⟩
    have hT : Function.Surjective ((Γc ⋙ qΓ).mapAddHom (X := P) (Y := P')) := by
      intro φ
      obtain ⟨ψ, hψ⟩ := qΓ.map_surjective φ
      obtain ⟨f, hf⟩ := double_map_surjective Γ hΓff ψ
      refine ⟨f, ?_⟩
      show qΓ.map (Γc.map f) = φ
      rw [← hψ]
      exact congrArg qΓ.map hf
    have hker : ∀ f g : P ⟶ P',
        ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).mapAddHom f =
          ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).mapAddHom g →
        (Γc ⋙ qΓ).mapAddHom f = (Γc ⋙ qΓ).mapAddHom g := by
      intro f g hfg
      obtain ⟨s, h0, h1⟩ := (double_homotopy_iff underlying hunderFF f g).1 (hHom f g hfg)
      obtain ⟨h'⟩ := (double_homotopy_iff Γ hΓff f g).2 ⟨s, h0, h1⟩
      exact HomotopyCategory.eq_of_homotopy _ _ h'
    have hker' : ∀ f g : P ⟶ P',
        (Γc ⋙ qΓ).mapAddHom f = (Γc ⋙ qΓ).mapAddHom g →
        ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).mapAddHom f =
          ((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).mapAddHom g := by
      intro f g hfg
      have h' := HomotopyCategory.homotopyOfEq _ _ hfg
      obtain ⟨s, h0, h1⟩ := (double_homotopy_iff Γ hΓff f g).1 ⟨h'⟩
      obtain ⟨h''⟩ := (double_homotopy_iff G hFF f g).2 ⟨s, h0, h1⟩
      exact DerivedCategory.Q_map_eq_of_homotopy (C := B) h''
    have hker0 : ∀ x : P ⟶ P',
        (((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ DerivedCategory.Q).mapAddHom
          (X := P) (Y := P')) x = 0 ↔
        ((Γc ⋙ qΓ).mapAddHom (X := P) (Y := P')) x = 0 := by
      intro x
      constructor
      · intro hx
        have h := hker x 0 (by rw [hx, map_zero])
        rwa [map_zero] at h
      · intro hx
        have h := hker' x 0 (by rw [hx, map_zero])
        rwa [map_zero] at h
    refine ⟨Stacks.addEquivOfSurjectiveKerEq _ _ hS hT hker0, fun f => ?_⟩
    exact Stacks.addEquivOfSurjectiveKerEq_apply _ _ hS hT hker0 f
  exact (affinePresentationComparison W Q E P P' ι ι') ⟨hBij, hReal, hIso, hHom⟩

/-- The affine comparison package of `affineClause_of_etaleTransport`, with the
conclusion and the isomorphisms in the standard (large) derived category of `B`,
transported from the locally small derived category. -/
theorem affineClause_of_etaleTransport_std
    {W : Scheme.{0}} [IsAffine W]
    {B : Type 2} [Category.{1} B] [Abelian B]
    [hstd : HasDerivedCategory.{2} B] [hloc : HasDerivedCategory.{1} B]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (EtaleRing(W)))]
    (G : FiniteLocallyFreeSheaf W ⥤ B) [G.Additive]
    (Φ : B ⥤ SheafOfModules.{1} (EtaleRing(W))) [Φ.Additive] [Φ.IsEquivalence]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (hΦFLF : ∀ M : FiniteLocallyFreeSheaf W,
      SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) (Φ.obj (G.obj M)))
    (hΨFF : (G ⋙ Φ).FullyFaithful)
    (E : @DerivedCategory B _ _ hstd) (P P' : Arrow (FiniteLocallyFreeSheaf W))
    (ι : (((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙
      @DerivedCategory.Q B _ _ hstd).obj P ≅ E))
    (ι' : (((G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙
      @DerivedCategory.Q B _ _ hstd).obj P' ≅ E)) :
    let underlying := (Scheme.Modules.isFiniteLocallyFree W).ι
    let Pc := underlying.mapArrow ⋙ cochainDoubleFunctor W.Modules (-1)
    let U : W.Opensᵒᵖ := op ⊤
    let RΓ := W.ringCatSheaf.obj.obj U
    let Γ : FiniteLocallyFreeSheaf W ⥤ ModuleCat.{0} RΓ :=
      underlying ⋙ Scheme.Modules.toPresheafOfModules W ⋙
        PresheafOfModules.evaluation W.ringCatSheaf.obj U
    let Γc := Γ.mapArrow ⋙ cochainDoubleFunctor (ModuleCat.{0} RΓ) (-1)
    let qΓ := HomotopyCategory.quotient (ModuleCat.{0} RΓ) (ComplexShape.up ℤ)
    let Q := (G.mapArrow ⋙ cochainDoubleFunctor B (-1)) ⋙ @DerivedCategory.Q B _ _ hstd
    let lifts (f : P ⟶ P') := Q.map f ≫ ι'.hom = ι.hom
    (∀ M : FiniteLocallyFreeSheaf W,
      Module.Finite RΓ (Γ.obj M) ∧ Module.Projective RΓ (Γ.obj M)) ∧
    (∃ e : (Q.obj P ⟶ Q.obj P') ≃+
        (qΓ.obj (Γc.obj P) ⟶ qΓ.obj (Γc.obj P')),
      ∀ f : P ⟶ P', e (Q.map f) = qΓ.map (Γc.map f)) ∧
    (∃ f : P ⟶ P', lifts f) ∧
    (∀ f : P ⟶ P', lifts f →
      ∃ e : HomotopyEquiv (Pc.obj P) (Pc.obj P'), e.hom = Pc.map f) ∧
    (∀ f g : P ⟶ P', lifts f → lifts g → Nonempty (Homotopy (Pc.map f) (Pc.map g))) := by
  let Qstd := @DerivedCategory.Q B _ _ hstd
  let Qloc := @DerivedCategory.Q B _ _ hloc
  let W' := HomotopyCategory.quasiIso B (ComplexShape.up ℤ)
  let eBEt := Localization.uniq (@DerivedCategory.Qh B _ _ hstd)
    (@DerivedCategory.Qh B _ _ hloc) W'
  let eQh := Localization.compUniqFunctor (@DerivedCategory.Qh B _ _ hstd)
    (@DerivedCategory.Qh B _ _ hloc) W'
  let α : Qstd ⋙ eBEt.functor ≅ Qloc :=
    Functor.isoWhiskerRight (@DerivedCategory.quotientCompQhIso B _ _ hstd).symm
        eBEt.functor ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (HomotopyCategory.quotient B (ComplexShape.up ℤ)) eQh ≪≫
      @DerivedCategory.quotientCompQhIso B _ _ hloc
  haveI : eBEt.functor.Additive := by
    rw [Localization.functor_additive_iff (@DerivedCategory.Qh B _ _ hstd) W']
    exact Functor.additive_of_iso eQh.symm
  let Ec : Arrow (FiniteLocallyFreeSheaf W) ⥤ CochainComplex B ℤ :=
    G.mapArrow ⋙ cochainDoubleFunctor B (-1)
  let αP : Qloc.obj (Ec.obj P) ≅ eBEt.functor.obj (Qstd.obj (Ec.obj P)) :=
    asIso (α.symm.hom.app (Ec.obj P))
  let αP' : Qloc.obj (Ec.obj P') ≅ eBEt.functor.obj (Qstd.obj (Ec.obj P')) :=
    asIso (α.symm.hom.app (Ec.obj P'))
  let E1 := eBEt.functor.obj E
  let ι1 : Qloc.obj (Ec.obj P) ≅ E1 := αP ≪≫ eBEt.functor.mapIso ι
  let ι1' : Qloc.obj (Ec.obj P') ≅ E1 := αP' ≪≫ eBEt.functor.mapIso ι'
  have hT := affineClause_of_etaleTransport G Φ hΦFLF hΨFF E1 P P' ι1 ι1'
  obtain ⟨h1, ⟨e1, he1⟩, h3, h4, h5⟩ := hT
  have hkey : ∀ g : Ec.obj P ⟶ Ec.obj P',
      eBEt.functor.map (Qstd.map g) = αP.inv ≫ (Qloc.map g ≫ αP'.hom) := by
    intro g
    have hnat := α.symm.hom.naturality g
    simp only [Functor.comp_map] at hnat
    apply (cancel_epi αP.hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hnat.symm
  have hι1 : ι1.hom = αP.hom ≫ eBEt.functor.map ι.hom := rfl
  have hι1' : ι1'.hom = αP'.hom ≫ eBEt.functor.map ι'.hom := rfl
  have hlift : ∀ f : P ⟶ P',
      (Qloc.map (Ec.map f) ≫ ι1'.hom = ι1.hom) ↔
        (Qstd.map (Ec.map f) ≫ ι'.hom = ι.hom) := by
    intro f
    constructor
    · intro hloc'
      apply (eBEt.fullyFaithfulFunctor.map_bijective _ _).injective
      rw [Functor.map_comp, hkey]
      simp only [Category.assoc]
      rw [← hι1', hloc', hι1]
      simp
    · intro hstd'
      apply (cancel_epi αP.inv).mp
      rw [hι1, hι1']
      calc αP.inv ≫ (Qloc.map (Ec.map f) ≫ (αP'.hom ≫ eBEt.functor.map ι'.hom))
          = (αP.inv ≫ (Qloc.map (Ec.map f) ≫ αP'.hom)) ≫ eBEt.functor.map ι'.hom := by
            simp only [Category.assoc]
        _ = eBEt.functor.map (Qstd.map (Ec.map f) ≫ ι'.hom) := by
            rw [(hkey (Ec.map f)).symm, Functor.map_comp]
        _ = eBEt.functor.map ι.hom := by rw [hstd']
        _ = αP.inv ≫ (αP.hom ≫ eBEt.functor.map ι.hom) := by simp
  let hom1 : (Qstd.obj (Ec.obj P) ⟶ Qstd.obj (Ec.obj P')) →+
      (Qloc.obj (Ec.obj P) ⟶ Qloc.obj (Ec.obj P')) :=
    { toFun := fun φ => αP.hom ≫ eBEt.functor.map φ ≫ αP'.inv
      map_zero' := by simp
      map_add' := by
        intro φ ψ
        simp [Preadditive.add_comp, Preadditive.comp_add] }
  have hconj1bij : Function.Bijective hom1 := by
    constructor
    · intro φ ψ h
      apply (eBEt.fullyFaithfulFunctor.map_bijective _ _).injective
      apply (cancel_epi αP.hom).mp
      apply (cancel_mono αP'.inv).mp
      simpa [hom1, Category.assoc] using h
    · intro ψ
      obtain ⟨φ, hφ⟩ := (eBEt.fullyFaithfulFunctor.map_bijective _ _).surjective
        (αP.inv ≫ ψ ≫ αP'.hom)
      exact ⟨φ, by simp [hom1, hφ]⟩
  let conj1 : (Qstd.obj (Ec.obj P) ⟶ Qstd.obj (Ec.obj P')) ≃+
      (Qloc.obj (Ec.obj P) ⟶ Qloc.obj (Ec.obj P')) :=
    AddEquiv.ofBijective hom1 hconj1bij
  have hconj : ∀ f : P ⟶ P',
      conj1 (Qstd.map (Ec.map f)) = Qloc.map (Ec.map f) := by
    intro f
    apply (cancel_mono αP'.hom).mp
    have hnat := α.symm.hom.naturality (Ec.map f)
    simp only [Functor.comp_map] at hnat
    show (αP.hom ≫ eBEt.functor.map (Qstd.map (Ec.map f)) ≫ αP'.inv) ≫ αP'.hom =
      Qloc.map (Ec.map f) ≫ αP'.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hnat.symm
  intro underlying Pc U RΓ Γ Γc qΓ Q lifts
  refine ⟨h1, ⟨conj1.trans e1, fun f => ?_⟩, ?_, ?_, ?_⟩
  · show e1 (conj1 (Qstd.map (Ec.map f))) = qΓ.map (Γc.map f)
    rw [hconj f]
    exact he1 f
  · obtain ⟨f, hf⟩ := h3
    exact ⟨f, (hlift f).mp hf⟩
  · intro f hf
    exact h4 f ((hlift f).mpr hf)
  · intro f g hf hg
    exact h5 f g ((hlift f).mpr hf) ((hlift g).mpr hg)

end HodgeAtoms.Stack
