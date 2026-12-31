module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_test_scalar
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)
open CategoryTheory.Sheaf Functor.Monoidal
set_option quotPrecheck false in
local notation "Sch" X:arg => (schemeStack X).toSchPseudofunctor
namespace Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- A character action pulls back to the scalar action computed at the
identity point of an affine test scheme. -/
theorem bigJFixed_loop_scalar_test {S : Scheme.{0}} {T : CommRingCat.{0}} {Q : StackInGroupoids.{0}}
    (t : StackInGroupoids.Hom (schemeStack (Spec T)) Q) (hQ : IsDeligneMumford Q)
    (f : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (K : DerivedCategory (DifferentialStackModules Q))
    (δ : 𝟙_ (DifferentialStackModules (schemeStack (Spec T))) ⟶ 𝟙_ _) (r : T)
    (hd : let V := IdAt (Spec T)
          δ.val.app (op V) (1 : (structureSheafCommRing (Sch (Spec T))).obj.obj (op V)) =
            (toSheafify (etaleTopology (Sch (Spec T))) (structurePresheaf (Sch (Spec T)))).app (op V)
              ((representedGlobalSectionsEvaluation (Spec T)).symm ((Scheme.ΓSpecIso T).inv r)))
    (hr : let z := ((t.vcomp f).app ⟨op (Spec T)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
          (Scheme.ΓSpecIso T).inv r = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S χ)) :
    (dmStackDerivedPullback t hQ DM[Spec T]).map
      (derivedUnitAction (Z := Q) (dmMonomialEndo f χ) K) =
      derivedUnitAction (Z := schemeStack (Spec T)) δ ((dmStackDerivedPullback t hQ DM[Spec T]).obj K) := by
  refine (bigJFixed_character_map t hQ DM[Spec T] f χ K).trans ?_
  suffices h : dmMonomialEndo (t.vcomp f) χ = δ by subst δ; rfl
  let V := IdAt (Spec T)
  let M := SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (Sch (Spec T))))
  let a := M.unitHomEquiv (dmMonomialEndo (t.vcomp f) χ)
  let b := M.unitHomEquiv δ
  have hv : a.val (op V) = b.val (op V) := by
    refine (dmMonomialEndo_identity_value (t.vcomp f) χ V.isEtale).trans ?_
    dsimp only at hr hd
    rw [← hr]
    exact hd.symm
  have ht := identityChart_isTerminal (AlgSpace.ofScheme.obj (Spec T))
  rw [identityChart_eq] at ht
  apply M.unitHomEquiv.injective
  apply Subtype.ext
  funext U
  let j := ht.some.from U.unop
  let φ := EtaleSiteHom.φ j
  let α := EtaleSiteHom.α j
  let k := (show U.unop ⟶ V from EtaleSiteHom.ofComponents (U := U.unop) (V := V) φ α (fun _ _ => Discrete.hom_eq (X := _) (Y := _))).op
  exact (a.property k).symm.trans ((congrArg _ hv).trans (b.property k))
end Stack
end HodgeAtoms
