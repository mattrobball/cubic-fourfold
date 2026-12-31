module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values

/-!
# Evaluating maps to a direct image at a cartesian section pair

For a map `k : f^* M ⟶ N`, the adjoint map `M ⟶ f_* N` sends a section `x` over `V` to the
section `k (s^* x)` over `W`, under the identification of sections of `f_* N` over `V` with
sections of `N` over `W` given by a cartesian section pair `s`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Let `φ` be a morphism of ringed topoi, `N` a module on the source, and `p` a section over `U`
of the inverse image of the sheaf represented by `W`, at which every sheaf evaluates bijectively.
Evaluation at `p` is an additive isomorphism from the sections of `φ_* N` over `W` to the sections
of `N` over `U`; it sends the value at `x` of the adjoint of a map `k : φ^* M ⟶ N` to `k` of the
pulled back section `x`. -/
@[blueprint "direct_image_point_evaluation_adjoint"]
theorem exists_directImage_pointEvaluation
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : RingedToposMorphism R S) (N : SheafOfModules.{u + 1} (ringCatSheaf S)) {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op U))
    (hev : ∀ F : Sheaf K (Type (u + 1)),
      Function.Bijective (evaluateDirectImageSection (F := F) φ.geometric p)) :
    ∃ ev : ((moduleDirectImage φ).obj N).val.obj (op W) ≃+ N.val.obj (op U),
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (k : (modulePullback R S φ).obj M ⟶ N)
        (x : M.val.obj (op W)),
        ev (((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k).val.app (op W) x) =
          k.val.app (op U) (modulePullbackPointValue φ M p x) := by
  let ev : ((moduleDirectImage φ).obj N).val.obj (op W) → N.val.obj (op U) := fun x =>
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N) φ.geometric p x
  have hbij : Function.Bijective ev := hev _
  have hadd : ∀ x y, ev (x + y) = ev x + ev y := (evaluateDirectImageSection_linear φ N p).1
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' ev hadd) hbij, fun M k x => ?_⟩
  exact ((modulePullbackPointValue_app φ M N k p x).trans
    (congrArg ev (modulePullbackMateOnTypes_homEquiv_section φ M N k W x))).symm

/-- Let `s` be a cartesian section pair from an étale chart `W` of `Y` to an étale chart `V` of
`X`, for a morphism `f : Y ⟶ X`, and `N` a sheaf of modules on `Y`. There is an additive
isomorphism from the sections over `V` of `f_* N` to the sections of `N` over `W` which, for every
map `k : f^* M ⟶ N` and every section `x` of `M` over `V`, sends the value at `x` of the adjoint
map to `k (s^* x)`. -/
@[blueprint "direct_image_cartesian_evaluation_adjoint"]
theorem exists_directImage_evaluation {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    (hcart : ∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hX hY).map a.op s))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    ∃ ev : ((moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).obj N).val.obj (op V) ≃+
        N.val.obj (op W),
      ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        (k : (modulePullback _ _ (inducedEtaleRingedToposMorphism f hX hY)).obj M ⟶ N)
        (x : M.val.obj (op V)),
        ev (((modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hX hY)).homEquiv M N k).val.app (op V) x) =
          k.val.app (op W) (etaleSectionPullbackPub f hX hY M V W s x) := by
  obtain ⟨ev, hev⟩ := exists_directImage_pointEvaluation
    (inducedEtaleRingedToposMorphism f hX hY) N
    ((sectionPairsToEtaleInverseImage hX hY f V).hom.app (op W) s)
    (evaluateDirectImageSection_sectionPair_bijective f hX hY V W s hcart)
  exact ⟨ev, fun M k x => (hev M k x).trans (congrArg (k.val.app (op W))
    (etaleSectionPullbackPub_eq_pointValue f hX hY M V W s x)).symm⟩

end HodgeAtoms.Stack
