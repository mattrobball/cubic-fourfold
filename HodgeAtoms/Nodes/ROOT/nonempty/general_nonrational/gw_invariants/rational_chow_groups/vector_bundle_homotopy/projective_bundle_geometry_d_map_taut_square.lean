module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

section SchemeTautologicalEpi
open TauCeti.AlgebraicGeometry.ProjectiveBundles


/-- The square of degree-one quotients over free maps, as a named proposition. -/
def IsTautSquare {T T' S S' : Scheme.{u}} (g : T' ⟶ T) (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T')
    (hsq : f ≫ π = π' ≫ g) (M : T.Modules) (M' : T'.Modules)
    (O1 : InvertibleSheaf S) (O1' : InvertibleSheaf S')
    (m : (Scheme.Modules.pullback g).obj M ⟶ M')
    (q : (Scheme.Modules.pullback π).obj M ⟶ O1.obj)
    (q' : (Scheme.Modules.pullback π').obj M' ⟶ O1'.obj)
    (i : (InvertibleSheaf.pullback f).obj O1 ≅ O1') : Prop :=
  (Scheme.Modules.pullbackComp π' g).hom.app M ≫
    (Scheme.Modules.pullbackCongr hsq.symm).hom.app M ≫
    (Scheme.Modules.pullbackComp f π).inv.app M ≫
    (Scheme.Modules.pullback f).map q ≫
    eqToHom (InvertibleSheaf.pullback_obj_obj f O1).symm ≫ i.hom.hom =
  (Scheme.Modules.pullback π').map m ≫ q'

/-- Unfolding equation for `IsTautSquare`, with the left composite bracketed before `i`. -/
theorem isTautSquare_iff {T T' S S' : Scheme.{u}} (g : T' ⟶ T) (f : S' ⟶ S) (π : S ⟶ T)
    (π' : S' ⟶ T') (hsq : f ≫ π = π' ≫ g) (M : T.Modules) (M' : T'.Modules)
    (O1 : InvertibleSheaf S) (O1' : InvertibleSheaf S')
    (m : (Scheme.Modules.pullback g).obj M ⟶ M')
    (q : (Scheme.Modules.pullback π).obj M ⟶ O1.obj)
    (q' : (Scheme.Modules.pullback π').obj M' ⟶ O1'.obj)
    (i : (InvertibleSheaf.pullback f).obj O1 ≅ O1') :
    IsTautSquare g f π π' hsq M M' O1 O1' m q q' i ↔
      ((Scheme.Modules.pullbackComp π' g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp f π).inv.app M ≫
        (Scheme.Modules.pullback f).map q ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f O1).symm) ≫ i.hom.hom =
      (Scheme.Modules.pullback π').map m ≫ q' := by
  simp only [IsTautSquare, Category.assoc]


/-- For an epimorphism `m : g^* D ⟶ D'` some isomorphism `f^* 𝒪(1) ≅ 𝒪(1)` makes the square of
degree-one quotients commute. -/
theorem schemeTautologicalO1_exists_isTautSquare {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (m : (Scheme.Modules.pullback g).obj D.obj ⟶ D'.obj) [hm : Epi m] :
    ∃ ι : (InvertibleSheaf.pullback (X := (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules))) (Y := (Scheme.Modules.projectiveBundle (D.obj : T.Modules))) (@Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property m hm)).obj (schemeTautologicalO1 D) ≅ schemeTautologicalO1 D',
      IsTautSquare (S := (Scheme.Modules.projectiveBundle (D.obj : T.Modules))) (S' := (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules))) g
      (@Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property m hm)
      (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)) (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules))
      (Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ g D.obj D'.obj m)
      D.obj D'.obj (schemeTautologicalO1 D) (schemeTautologicalO1 D') m
      (schemeQuasicoherentDegreeOneQuotient D) (schemeQuasicoherentDegreeOneQuotient D') ι := by
  let f : (Scheme.Modules.projectiveBundle (D'.obj : T'.Modules)) ⟶ (Scheme.Modules.projectiveBundle (D.obj : T.Modules)) := (@Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property m hm)
  let π := (Scheme.Modules.projectiveBundleπ (D.obj : T.Modules))
  let π' := (Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules))
  have hsq : f ≫ π = π' ≫ g :=
    Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ g D.obj D'.obj m
  classical
  let q := (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
    (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
    (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
    (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
    eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
  let q' := (Scheme.Modules.pullback π').map m ≫ schemeQuasicoherentDegreeOneQuotient D'
  have := schemeTautologicalQuotient_epi D
  have := schemeTautologicalQuotient_epi D'
  have : (Scheme.Modules.pullback f).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction f)
  have : (Scheme.Modules.pullback π').PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction π')
  have : Epi ((Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D)) :=
    Functor.map_epi _ _
  have : Epi ((Scheme.Modules.pullback π').map m) := Functor.map_epi _ _
  have : Epi q := by
    dsimp only [q]
    have h₁ : Epi ((Scheme.Modules.pullbackComp π' g).hom.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackComp π' g).app D.obj))
    have h₂ : Epi ((Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackCongr hsq.symm).app D.obj))
    have h₃ : Epi ((Scheme.Modules.pullbackComp f π).inv.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackComp f π).app D.obj))
    exact epi_comp' h₁ (epi_comp' h₂ (epi_comp' h₃
      (epi_comp' inferInstance (IsIso.epi_of_iso _))))
  have hq'epi : Epi q' := epi_comp' inferInstance (schemeTautologicalQuotient_epi D')
  obtain ⟨φ, hφepi, hφm, k, hk, hsqr⟩ := projectiveBundleMap_relativeProj_square_epi g D D' m
  obtain ⟨w, ψ, hψ⟩ := relativeProj_degreeOneQuotient_pullback g D D' φ m hφm k hk
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)).obj ⟶
      (schemeTautologicalO1 D').obj, q ≫ Ψ = q' :=
    tautologicalQuotient_factorization_transport g D D' m f hsq k hsqr w ψ hψ
  have : Epi Ψ := epi_of_epi_fac hΨ
  have := ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)).property
  have := (schemeTautologicalO1 D').property
  have : IsIso Ψ := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible Ψ
  let φ' : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
      schemeTautologicalO1 D' := ObjectProperty.isoMk _ (asIso Ψ)
  have hφ' : q ≫ φ'.hom.hom = q' := hΨ
  exact ⟨φ', (isTautSquare_iff g f π π' hsq D.obj D'.obj (schemeTautologicalO1 D)
    (schemeTautologicalO1 D') m (schemeQuasicoherentDegreeOneQuotient D)
    (schemeQuasicoherentDegreeOneQuotient D') φ').2 hφ'⟩

end SchemeTautologicalEpi

end HodgeAtoms.Stack
