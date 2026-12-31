module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_variable_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.CategoryTheory.Adjunction.UniversalArrowTransport

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image stage is already invertible before localization.
We use the variable argument of cotangentMap_isIso_of_inverseImage. -/
theorem affineObstruction_inverse_transfer
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (s : A ⟶ B) (t : A' ⟶ B') (g : RingedToposMorphism B B')
    (b : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map s ≫ g.structureMap = b ≫ t)
    [IsIso g.structureMap] [IsIso b]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] :
    IsIso (cotangentTransferComplexMap s t g b comm) := by
  let F := modulePullback B B' g
  let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B B' g
  let hAdd : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let k := (ringedToposCotangentSimplicialMap_exists s t g b comm).choose
  let P := cotangentSimplicialModuleOfSheafMap.{w} s
  let Q := cotangentSimplicialModuleOfSheafMap.{w} t
  let l : P ⋙ F ⟶ Q := (adj.whiskerRight _).homEquiv P Q |>.symm k
  have hl : IsIso l := by
    -- Test the transpose against every target module, degree by degree.
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ l ?_
    intro Δ
    obtain ⟨⟨n⟩⟩ := Δ
    let i := op (SimplexCategory.mk n)
    let R := moduleDirectImage g
    let u : P.obj i ⟶ R.obj (Q.obj i) := k.app i
    change IsIso ((adj.homEquiv (P.obj i) (Q.obj i)).symm u)
    apply Stacks.CategoryTheory.Adjunction.isIso_homEquiv_symm_of_bijective adj u
    intro M
    let H := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    obtain ⟨v, e, he, hv⟩ := cotangentVariableTransport g.geometric s t b g.structureMap n (H.obj M)
    obtain ⟨c, hc⟩ := cotangentVariableDifferentials s n (R.obj M)
    obtain ⟨d, hd⟩ := cotangentVariableDifferentials t n M
    let E : (Q.obj i ⟶ M) ≃ (P.obj i ⟶ R.obj M) := (d.trans e).trans c.symm
    have hu : (fun f : Q.obj i ⟶ M => u ≫ R.map f) = E := by
      funext f
      apply c.injective
      refine Eq.trans ?_ (c.apply_symm_apply (e (d f))).symm
      apply NatTrans.ext
      funext W
      obtain ⟨V⟩ := W
      apply ConcreteCategory.hom_ext
      intro x
      refine (hc (u ≫ R.map f) V x).trans ?_
      apply evaluateDirectImageSection_ext g.geometric (F := H.obj M) (V := V)
      intro U p
      let z := cotangentSheafGenerator s n V (MvPolynomial.X x)
      refine (evaluateDirectImageSection_map g.geometric (H.map f) p
        (u.val.app (op V) z)).trans ?_
      refine Eq.trans ?_ (he (d f) V U p x).symm
      refine Eq.trans ?_ (hd f U (v V U p x)).symm
      have hk := (ringedToposCotangentSimplicialMap_exists s t g b comm).choose_spec.1
        n V U p (MvPolynomial.X x)
      exact congrArg (fun y => f.val.app (op U) y) (hk.trans
        (congrArg (cotangentSheafGenerator t n U) (hv V U p x)))
    rw [hu]
    exact E.bijective
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj P
  let m := (E.app P).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  let em := (E.app P) ≪≫ (AlgebraicTopology.alternatingFaceMapComplex _).mapIso (asIso l)
  let en := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat) ≪≫
    (ComplexShape.embeddingDownNat.extendFunctor _).mapIso em
  have hn : IsIso n := by
    change IsIso en.hom
    exact en.isIso_hom
  exact hn

end HodgeAtoms.Stack
