module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option backward.isDefEq.respectTransparency false in
/-- The conormal frame of the regular principal quotient sends one to the
class of its defining equation on the identity étale chart. The point used
to pull back the equation exists and its choice does not affect the value. -/
theorem bigJFixed_principal_frame {R : Type} [CommRing R] (t : R) (ht : IsSMulRegular R t) :
    let I := Ideal.span ({t} : Set R)
    let P := Spec (.of R)
    let U := Spec (.of (R ⧸ I))
    let i : U ⟶ P := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let F := (schemeStack U).toSchPseudofunctor
    let V : AlgebraicSpaceEtaleObject F :=
      ⟨AlgSpace.ofScheme.obj U, 𝟙 F,
       isRepresentableWith_strongTrans_id (U := U) (P := @Etale) (fun _ => inferInstance)⟩
    let A := (sheafify (etaleTopology F) (structurePresheaf F)).obj (op V)
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let B := (g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj (OpenAt P ⊤)))).obj.obj (op V)
    Nonempty B ∧ ∃ (e : 𝟙_ (DifferentialStackModules (schemeStack U)) ≅ comparisonIdeal i)
      (s : (cotangentKernelInSourceRing.{1} g.structureMap).val.obj (op V)),
      e.hom.val.app (op V) (1 : A) = cotangentKernelSectionClass g.structureMap s ∧
      ∀ p : B, cotangentKernelSectionValue g.structureMap s =
        cotangentPulledBackRingSections g.geometric (𝟙 _) p
          (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom
            (ULift.up ((Scheme.ΓSpecIso (.of R)).inv t))) := by
  intro I P U i F V A hP hU g B
  have : AlgebraicGeometry.IsClosedImmersion i :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective
  obtain ⟨x, hx, _, hi⟩ := bigJFixed_principal_section t ht
  obtain ⟨p, e, s, he, hs⟩ := bigJFixed_conormal_generator i x hi
    (bigJFixed_open_terminal U).some V
  refine ⟨⟨p⟩, e, s, he, fun q => ?_⟩
  rw [(bigJFixed_open_unique i V).allEq q p]
  change i.ker.sheafι.val.app (op ⊤) x = (Scheme.ΓSpecIso (.of R)).inv t at hx
  rw [← hx]
  exact hs

end HodgeAtoms
