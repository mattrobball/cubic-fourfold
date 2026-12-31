module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.frameExists
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.matrix.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.unitScalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.orderedDeterminantBaseChange.idealSection_baseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.orderedDeterminantBaseChange.conormalSection_cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.orderedDeterminantBaseChange.exteriorFrame_square

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback pullbackComp pullbackCongr
  pullbackObjUnitIso pullbackExteriorPowerComparison)

open scoped MonoidalCategory

set_option quotPrecheck false in
local notation "μ[" A ", " y "]" =>
  ((tildeSelf (R := CommRingCat.of A)).inv ≫
    (tilde.functor (CommRingCat.of A)).map (y • 𝟙 (ModuleCat.of A A)) ≫
      (tildeSelf (R := CommRingCat.of A)).hom :
        𝟙_ (Spec (CommRingCat.of A)).Modules ⟶ 𝟙_ (Spec (CommRingCat.of A)).Modules)

namespace HodgeAtoms


universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

/-- The ordered frame of the determinant of the conormal module commutes with base change. -/
theorem IsOrderedConormalDeterminant.baseChange
    {C P C' P' : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i] (i' : C' ⟶ P') [IsClosedImmersion i'] (h : P' ⟶ P) (g' : C' ⟶ C)
    (sqi : IsPullback g' i' i h) {c : ℕ}
    {A A' : Type u} [CommRing A] [CommRing A'] (χ : A →+* A') (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))).comap χ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (a' : Spec (CommRingCat.of A') ⟶ P') [IsOpenImmersion a']
    (sqa : IsPullback a' (Spec.map (CommRingCat.ofHom χ)) h a)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (k' : Spec (CommRingCat.of (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))) ⟶
      C')
    (sq' : IsPullback k' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))))) i' a')
    (ek : k' ≫ g' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k)
    (N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj) (hN : IsConormalBaseChange sqi.w N)
    (ν : (pullback g').obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅
      (SheafOfModules.exteriorPower C'.sheaf c).obj i'.conormal.obj)
    (hν : ν.hom = (Scheme.Modules.pullbackExteriorPowerComparison g' c).app i.conormal.obj ≫
      (SheafOfModules.exteriorPower C'.sheaf c).map N.hom)
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (χ ∘ r)))
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (H : IsOrderedConormalDeterminant i r a k sq eI eE) :
    ∃ eI' : (pullback a').obj i'.ker.sheaf ≅ tilde (ModuleCat.of A'
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))),
      IsOrderedConormalDeterminant i' (χ ∘ r) a' k' sq' eI'
        (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict _ k eE) := by
  classical
  let I : Ideal A := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
  let I' : Ideal A' := Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))
  let j : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom χ)
  let q : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let q' : Spec (CommRingCat.of (A' ⧸ I')) ⟶ Spec (CommRingCat.of A') :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I'))
  let gq : Spec (CommRingCat.of (A' ⧸ I')) ⟶ Spec (CommRingCat.of (A ⧸ I)) :=
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap I' χ hI))
  have hImap : I' = I.map χ := by
    simpa only [I, I'] using HodgeAtoms.span_range_dotProductEquiv_comp χ r
  have hsq_quot : IsPullback gq q' q j :=
    HodgeAtoms.isPullback_specMap_quotientMap χ I I' hImap hI
  have hker_open : q'.ker = i'.ker.comap a' :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion a' sq'.flip
  have hker_aff : q'.ker = AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
      (I'.map (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom) := by
    have h := AlgebraicGeometry.Scheme.Hom.ker_Spec_map
      (CommRingCat.ofHom (Ideal.Quotient.mk I'))
    rw [CommRingCat.hom_ofHom, Ideal.mk_ker] at h
    exact h
  have hIdealTilde :
      (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTopSheafIsoTilde
        (R := CommRingCat.of A') I').hom ≫
        (tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (Submodule.subtype I')) ≫
        (tildeSelf (R := CommRingCat.of A')).hom =
      (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
        (I'.map (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom)).sheafι :=
    compat_ofIdealTop_helper (R := CommRingCat.of A') I'
  let ρ1 := ((Scheme.Modules.restrictFunctorIsoPullback a').app i'.ker.sheaf).symm
  let ρ2 := i'.ker.restrictSheafIso a'
  let ρ3 := (eqToIso (congrArg AlgebraicGeometry.Scheme.IdealSheafData.sheaf hker_open)).symm
  let ρ4 := eqToIso (congrArg AlgebraicGeometry.Scheme.IdealSheafData.sheaf hker_aff)
  let ρ5 := AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTopSheafIsoTilde
    (R := CommRingCat.of A') I'
  let eI' : (pullback a').obj i'.ker.sheaf ≅ tilde (ModuleCat.of A' I') :=
    ρ1 ≪≫ ρ2 ≪≫ ρ3 ≪≫ ρ4 ≪≫ ρ5
  have hE' : eI'.hom =
      ρ1.hom ≫ ρ2.hom ≫ ρ3.hom ≫ ρ4.hom ≫ ρ5.hom := by
    simp only [eI', Iso.trans_hom]
  have transport_idealι_symm : ∀ {Z : Scheme.{u}} {J₁ J₂ : Z.IdealSheafData} (h : J₁ = J₂),
      (eqToIso (congrArg AlgebraicGeometry.Scheme.IdealSheafData.sheaf h)).symm.hom ≫
          J₁.sheafι = J₂.sheafι := by
    intro Z J₁ J₂ h
    cases h
    rfl
  have transport_idealι_hom : ∀ {Z : Scheme.{u}} {J₁ J₂ : Z.IdealSheafData} (h : J₁ = J₂),
      (eqToIso (congrArg AlgebraicGeometry.Scheme.IdealSheafData.sheaf h)).hom ≫
          J₂.sheafι = J₁.sheafι := by
    intro Z J₁ J₂ h
    cases h
    rfl
  have h5 : ρ5.hom ≫ (tilde.functor (CommRingCat.of A')).map
        (ModuleCat.ofHom (Submodule.subtype I')) ≫
        (tildeSelf (R := CommRingCat.of A')).hom =
      (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
        (I'.map (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom)).sheafι := by
    dsimp only [ρ5]
    exact hIdealTilde
  have h4 : ρ4.hom ≫
      (AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop
        (I'.map (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom)).sheafι =
      q'.ker.sheafι := by
    dsimp only [ρ4]
    exact transport_idealι_hom hker_aff
  have h3 : ρ3.hom ≫ q'.ker.sheafι = (i'.ker.comap a').sheafι := by
    dsimp only [ρ3]
    exact transport_idealι_symm hker_open
  have h2 : ρ2.hom ≫ (i'.ker.comap a').sheafι =
      (Scheme.Modules.restrictFunctor a').map i'.ker.sheafι ≫
        (Scheme.Modules.restrictUnitIso a').hom := by
    dsimp only [ρ2]
    exact i'.ker.restrictSheafIso_hom_sheafι a'
  have h1 : ρ1.hom ≫ (Scheme.Modules.restrictFunctor a').map i'.ker.sheafι ≫
        (Scheme.Modules.restrictUnitIso a').hom =
      (pullback a').map i'.ker.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a').hom := by
    let e := Scheme.Modules.restrictFunctorIsoPullback a'
    let f := i'.ker.sheafι
    have hinv : ρ1.hom ≫ (Scheme.Modules.restrictFunctor a').map f =
        (pullback a').map f ≫ e.inv.app (𝟙_ P'.Modules) := by
      dsimp only [ρ1]
      change e.inv.app i'.ker.sheaf ≫ (Scheme.Modules.restrictFunctor a').map f =
        (pullback a').map f ≫ e.inv.app (𝟙_ P'.Modules)
      exact (e.inv.naturality f).symm
    calc ρ1.hom ≫ (Scheme.Modules.restrictFunctor a').map f ≫
          (Scheme.Modules.restrictUnitIso a').hom
        = (ρ1.hom ≫ (Scheme.Modules.restrictFunctor a').map f) ≫
            (Scheme.Modules.restrictUnitIso a').hom := (Category.assoc _ _ _).symm
      _ = ((pullback a').map f ≫ e.inv.app (𝟙_ P'.Modules)) ≫
            (Scheme.Modules.restrictUnitIso a').hom := by rw [hinv]
      _ = (pullback a').map f ≫
            (e.inv.app (𝟙_ P'.Modules) ≫
              (Scheme.Modules.restrictUnitIso a').hom) := Category.assoc _ _ _
      _ = (pullback a').map f ≫
            (Scheme.Modules.pullbackObjUnitIso a').hom := by
        congr 1
        have hu : e.hom.app (𝟙_ P'.Modules) ≫
            (Scheme.Modules.pullbackObjUnitIso a').hom =
            (Scheme.Modules.restrictUnitIso a').hom :=
          Scheme.Modules.restrictFunctorIsoPullback_unit a'
        calc e.inv.app (𝟙_ P'.Modules) ≫ (Scheme.Modules.restrictUnitIso a').hom
            = e.inv.app (𝟙_ P'.Modules) ≫
                (e.hom.app (𝟙_ P'.Modules) ≫
                  (Scheme.Modules.pullbackObjUnitIso a').hom) := by rw [← hu]
          _ = (e.inv.app (𝟙_ P'.Modules) ≫ e.hom.app (𝟙_ P'.Modules)) ≫
                (Scheme.Modules.pullbackObjUnitIso a').hom := (Category.assoc _ _ _).symm
          _ = (Scheme.Modules.pullbackObjUnitIso a').hom := by
                rw [Iso.inv_hom_id_app e (𝟙_ P'.Modules), Category.id_comp]
  have hfirst' : eI'.hom ≫ (tilde.functor (CommRingCat.of A')).map
        (ModuleCat.ofHom (Submodule.subtype I')) ≫
        (tildeSelf (R := CommRingCat.of A')).hom =
      (pullback a').map i'.ker.sheafι ≫ (Scheme.Modules.pullbackObjUnitIso a').hom := by
    rw [hE']
    let T : tilde (ModuleCat.of A' I') ⟶ 𝟙_ (Spec (CommRingCat.of A')).Modules :=
      (tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (Submodule.subtype I')) ≫
        (tildeSelf (R := CommRingCat.of A')).hom
    change (ρ1.hom ≫ ρ2.hom ≫ ρ3.hom ≫ ρ4.hom ≫ ρ5.hom) ≫ T = _
    have hreassoc : (ρ1.hom ≫ ρ2.hom ≫ ρ3.hom ≫ ρ4.hom ≫ ρ5.hom) ≫ T =
        ρ1.hom ≫ ρ2.hom ≫ ρ3.hom ≫ ρ4.hom ≫ (ρ5.hom ≫ T) := by
      calc
        (ρ1.hom ≫ ρ2.hom ≫ ρ3.hom ≫ ρ4.hom ≫ ρ5.hom) ≫ T
            = ρ1.hom ≫ ((ρ2.hom ≫ ρ3.hom ≫ ρ4.hom ≫ ρ5.hom) ≫ T) :=
              Category.assoc ρ1.hom _ T
        _ = ρ1.hom ≫ (ρ2.hom ≫ ((ρ3.hom ≫ ρ4.hom ≫ ρ5.hom) ≫ T)) := by
              rw [Category.assoc ρ2.hom _ T]
        _ = ρ1.hom ≫ (ρ2.hom ≫ (ρ3.hom ≫ ((ρ4.hom ≫ ρ5.hom) ≫ T))) := by
              rw [Category.assoc ρ3.hom _ T]
        _ = ρ1.hom ≫ (ρ2.hom ≫ (ρ3.hom ≫ (ρ4.hom ≫ (ρ5.hom ≫ T)))) := by
              rw [Category.assoc ρ4.hom _ T]
    rw [hreassoc]
    dsimp only [T]
    rw [h5, h4, h3, h2, h1]
  refine ⟨eI', ?_⟩
  rw [isOrderedConormalDeterminant_iff]
  refine ⟨?_, ?_⟩
  · exact hfirst'
  · let Y : Scheme.{u} := Spec (CommRingCat.of (A ⧸ I))
    let Y' : Scheme.{u} := Spec (CommRingCat.of (A' ⧸ I'))
    let E : C.Modules := i.conormal.obj
    let E' : C'.Modules := i'.conormal.obj
    let Nold : Y.Modules := (pullback k).obj E
    let Nnew : Y'.Modules := (pullback k').obj E'
    let rI : Fin c → I := fun t => ⟨r t, by
      change r t ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
      rw [koszulSequenceIdeal_eq_functionalRange]
      exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
    let rI' : Fin c → I' := fun t => ⟨(χ ∘ r) t, by
      change (χ ∘ r) t ∈ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))
      rw [koszulSequenceIdeal_eq_functionalRange]
      exact Ideal.subset_span (by simp [List.mem_ofFn])⟩
    let mk : Fin c → (SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf ⟶
        (pullback a).obj i.ker.sheaf) := fun t =>
      (tildeSelf (R := CommRingCat.of A)).inv ≫
        (tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI t))) ≫ eI.inv
    let mk' : Fin c → (SheafOfModules.unit (Spec (CommRingCat.of A')).ringCatSheaf ⟶
        (pullback a').obj i'.ker.sheaf) := fun t =>
      (tildeSelf (R := CommRingCat.of A')).inv ≫
        (tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' (rI' t))) ≫ eI'.inv
    let v : (pullback q).obj ((pullback a).obj i.ker.sheaf) ≅ Nold :=
      (pullbackComp q a).app i.ker.sheaf ≪≫
        (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫
        ((pullbackComp k i).app i.ker.sheaf).symm ≪≫
        (pullback k).mapIso i.conormalObjIsoPullbackKer.symm
    let v' : (pullback q').obj ((pullback a').obj i'.ker.sheaf) ≅ Nnew :=
      (pullbackComp q' a').app i'.ker.sheaf ≪≫
        (pullbackCongr sq'.w.symm).app i'.ker.sheaf ≪≫
        ((pullbackComp k' i').app i'.ker.sheaf).symm ≪≫
        (pullback k').mapIso i'.conormalObjIsoPullbackKer.symm
    let m : Fin c → (𝟙_ Y.Modules ⟶ Nold) := fun t =>
      (pullbackObjUnitIso q).inv ≫ (pullback q).map (mk t) ≫ v.hom
    let m' : Fin c → (𝟙_ Y'.Modules ⟶ Nnew) := fun t =>
      (pullbackObjUnitIso q').inv ≫ (pullback q').map (mk' t) ≫ v'.hom
    let s : Fin c → Nold.val.obj (Opposite.op ⊤) := fun t =>
      (m t).val.app (Opposite.op ⊤) (1 : Γ(Y, ⊤))
    let s' : Fin c → Nnew.val.obj (Opposite.op ⊤) := fun t =>
      (m' t).val.app (Opposite.op ⊤) (1 : Γ(Y', ⊤))
    have h2orig : ((eE.inv ≫ (pullbackExteriorPowerComparison k c).app E).val.app
          (Opposite.op ⊤) (1 : Γ(Y, ⊤))) =
        Nold.exteriorPowerMk (R := Y.sheaf) (Opposite.op ⊤) s := by
      rw [SheafOfModules.exteriorPowerMk_def (R := Y.sheaf) (M := Nold) (n := c)
        (U := Opposite.op ⊤) (m := s)]
      exact ((isOrderedConormalDeterminant_iff i r a k sq eI eE).mp H).2
    have hMonoI : Mono ((pullback a').map i'.ker.sheafι ≫
        (pullbackObjUnitIso a').hom) := by
      have hm : Mono (ModuleCat.ofHom (Submodule.subtype I')) :=
        (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      have hm' : Mono ((tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (Submodule.subtype I'))) :=
        TauCeti.AlgebraicGeometry.mono_tilde_map
          (R := CommRingCat.of A') (ModuleCat.ofHom (Submodule.subtype I'))
      exact mono_frame_chase eI' _ (tildeSelf (R := CommRingCat.of A')) _ hfirst' hm'
    have hMkScalar_old (t : Fin c) :
        mk t ≫ ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom) =
          μ[A, r t] := by
      have hfirstOld := ((isOrderedConormalDeterminant_iff i r a k sq eI eE).mp H).1
      have hp : ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI t)) ≫
          ModuleCat.ofHom (Submodule.subtype I) = r t • 𝟙 (ModuleCat.of A A) := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        change x • (r t) = (r t) • x
        rw [smul_eq_mul, smul_eq_mul, mul_comm]
      exact toSpan_frame_chase (tilde.functor (CommRingCat.of A)) eI
        (ModuleCat.ofHom (Submodule.subtype I)) (tildeSelf (R := CommRingCat.of A))
        ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A I (rI t))) hfirstOld hp
    have hMkScalar_new (t : Fin c) :
        mk' t ≫ ((pullback a').map i'.ker.sheafι ≫ (pullbackObjUnitIso a').hom) =
          μ[A', (χ ∘ r) t] := by
      have hp : ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' (rI' t)) ≫
          ModuleCat.ofHom (Submodule.subtype I') = (χ ∘ r) t • 𝟙 (ModuleCat.of A' A') := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        change x • (χ ∘ r) t = ((χ ∘ r) t) • x
        rw [smul_eq_mul, smul_eq_mul, mul_comm]
      exact toSpan_frame_chase (tilde.functor (CommRingCat.of A')) eI'
        (ModuleCat.ofHom (Submodule.subtype I')) (tildeSelf (R := CommRingCat.of A'))
        ((pullback a').map i'.ker.sheafι ≫ (pullbackObjUnitIso a').hom)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' (rI' t))) hfirst' hp
    obtain ⟨μ, hμ1, hμ2⟩ := isConormalBaseChange_clauses hN
    have hmk (t : Fin c) := idealSection_baseChange a a' j h sqa.w
      i.ker.sheafι i'.ker.sheafι μ hμ1 hMonoI (mk t) (mk' t) (by
        erw [hMkScalar_old t, hMkScalar_new t]
        exact unitScalar_pullback χ (r t))
    have hm (t : Fin c) := conormalSection_cube i i' h g' sqi.w a a' j sqa.w
      q q' gq hsq_quot.w k k' ek sq.w sq'.w N μ hμ2 (mk t) (mk' t) (hmk t)
    have hw := exteriorFrame_square k k' gq g' ek c N ν hν eE m m' hm h2orig
    exact hw.trans (SheafOfModules.exteriorPowerMk_def (R := Y'.sheaf) Nnew (op ⊤) s')

end HodgeAtoms
