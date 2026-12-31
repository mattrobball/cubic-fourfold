module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data.characters.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transportTransposeSelector
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomialMean_intertwines
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.dmConjugatedMap_faces
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization


/-- Averaging a map by conjugation and constant coefficient gives an
equivariant map for an action with the standard torus faces. -/
theorem splitTorusAverage_invariant {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let X := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let U := groupSchemeActionProduct T.X X
    let V := groupSchemeActionProduct T.X U
    let Z := tripDom (G := T.X) X.toBase
    let t := trivialDmStackGroupAction T Y
    let p : StackInGroupoids.Hom U.X X.X := groupSchemeActionProjectionPseudofunctor T.X X
    let q : StackInGroupoids.Hom V.X U.X := groupSchemeActionProjectionPseudofunctor T.X U
    ∀ (a : DmStackGroupAction (G := T.X) X.X X.toBase)
      (hX : IsDeligneMumford X.X) (hU : IsDeligneMumford U.X) (hZ : IsDeligneMumford Z),
      a.mulStack = t.mulStack →
      ∀ (K L : DerivedCategory.{u + 1} (DifferentialStackModules X.X))
        (x : EquivariantActionGroupoidDescent S T.X hX a K hU inferInstance hZ inferInstance)
        (y : EquivariantActionGroupoidDescent S T.X hX a L hU inferInstance hZ inferInstance)
        (f : K ⟶ L),
        let P := dmStackDerivedPullback p hX hU
        let A := dmStackDerivedPullback a.smul hX hU
        let adj := (Sheaf.derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism p hX hU)).derivedAdj
        IsEquivariantDerivedHom hX a x y
          (adj.homEquiv _ _ (x.descentIso.hom ≫ A.map f ≫ y.descentIso.inv) ≫
            splitTorusZeroRet r X hX L y.quasicoherent) := by
  intro T X U V Z t p q a hX hU hZ hmul K L x y f P A adj
  classical
  have hq : a.faceDrop = t.faceDrop :=
    equivariantLinearization_hbq_action_product_hom_ext
      (a.faceDrop_fst.trans t.faceDrop_fst.symm) (a.faceDrop_snd.trans t.faceDrop_snd.symm)
  have hm : a.mulWhisker = t.mulWhisker := by
    apply equivariantLinearization_hbq_action_product_hom_ext
    · rw [a.mulWhisker_fst, t.mulWhisker_fst, hmul]
    · exact a.mulWhisker_snd.trans t.mulWhisker_snd.symm
  have hb : (a.assoc.vcomp a.actWhisker).vcomp (actFst (G := T.X) X.toBase) =
      t.assoc.vcomp (actFst (G := T.X) U.toBase) := by
    rw [strongTrans_vcomp_assoc, a.actWhisker_fst, a.assoc_fst]
    exact t.assoc_fst.symm
  let hV := groupSchemeActionProduct_isDeligneMumford T U hU
  let Q := dmStackDerivedPullback a.faceDrop hU hZ
  let M := dmStackDerivedPullback a.mulWhisker hU hZ
  let B := dmStackDerivedPullback (a.assoc.vcomp a.actWhisker) hU hZ
  let D := dmStackDerivedPullback q hU hV
  let F := dmStackDerivedPullback t.assoc hV hZ
  let adjQ := (Sheaf.derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism a.faceDrop hU hZ)).derivedAdj
  let adjD := (Sheaf.derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism q hU hV)).derivedAdj
  have : P.IsLeftAdjoint := adj.isLeftAdjoint
  have : A.IsLeftAdjoint := (Sheaf.derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism a.smul hX hU)).derivedAdj.isLeftAdjoint
  obtain ⟨inv, h₁, h₂⟩ := trivialAction_assoc_hasInverse T Y
  have : F.IsEquivalence :=
    dmStackDerivedPullback_isEquivalence_of_inverse t.assoc inv h₁ h₂ hV hZ
  obtain ⟨er⟩ := nonempty_dmStackDerivedPullback_comp_iso q t.assoc a.faceDrop
    ((trivialAction_assoc_proj T Y).trans hq.symm) hU hV hZ
  let I := TauCeti.SplitTorus.characterGroup (Fin r)
  let s : I → (P.obj L ⟶ P.obj L) := fun i =>
    derivedUnitAction (Z := U.X) (splitTorusMonomialMultiplication X i) (P.obj L)
  let s' : I → (D.obj (P.obj L) ⟶ D.obj (P.obj L)) := fun i =>
    derivedUnitAction (Z := V.X) (splitTorusMonomialMultiplication U i) (D.obj (P.obj L))
  let z := fun i : I =>
    dmMonomialEndo (t.assoc.vcomp (actFst (G := T.X) U.toBase)) i
  let u : I → (Q.obj (P.obj L) ⟶ Q.obj (P.obj L)) :=
    fun i => derivedUnitAction (Z := Z) (z i) (Q.obj (P.obj L))
  have he : ∀ i, F.map (s' i) ≫ er.hom.app (P.obj L) = er.hom.app (P.obj L) ≫ u i := by
    intro i
    rw [show F.map (s' i) = derivedUnitAction (Z := Z) (z i) (F.obj (D.obj (P.obj L))) from
      dmStackDerivedPullback_map_splitTorusMonomial U hV hZ t.assoc i _]
    exact derivedUnitAction_naturality _
  have hL := dmStackDerivedPullback_proj_isDmSmallQcoh r X hX L y.quasicoherent
  obtain ⟨r', hr'⟩ := transportTransposeSelector (P := D) (Q := Q) adjD adjQ F er s' u he
    (splitTorusZeroRet r U hU (P.obj L) hL)
  obtain ⟨i,j,hij⟩ := dmConjugatedMap_faces hX hU hZ
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) x.faceDropAction a.mul_smul.symm
  rw [isEquivariantDerivedHom_iff]
  refine monomialMean_intertwines (P := P) (Q := Q) adj adjQ A M B i j
    x.descentIso y.descentIso s u (splitTorusZeroRet r X hX L y.quasicoherent) r'
    (splitTorusZeroRet_monomial r X hX L y.quasicoherent)
    (fun l => (hr' l).trans (splitTorusZeroRet_monomial r U hU _ hL l))
    (fun f g => splitTorusMonomial_hom_ext r X hX L y.quasicoherent P f g)
    (fun f g => splitTorusMonomial_hom_ext r X hX L y.quasicoherent A f g)
    ?_ ?_ ?_ (x.descentIso.hom ≫ A.map f ≫ y.descentIso.inv) ?_
  · change derivedUnitAction (Z := U.X)
      (splitTorusMonomialMultiplication X (0 : Fin r → ℤ)) (P.obj L) = _
    rw [splitTorusMonomialMultiplication_zero, derivedUnitAction_id]
  · intro l
    let c := dmMonomialEndo (a.faceDrop.vcomp (actFst (G := T.X) X.toBase))
      l
    have hM : M.map (s l) = derivedUnitAction (Z := Z) (c ≫ z l) (M.obj (P.obj L)) := by
      refine (dmStackDerivedPullback_map_splitTorusMonomial X hU hZ a.mulWhisker l _).trans ?_
      have h : dmMonomialEndo (a.mulWhisker.vcomp (actFst (G := T.X) X.toBase))
          l = c ≫ z l := by
        dsimp only [c, z]
        rw [hm, hq, ← trivialAction_hfst_b_eq T Y]
        exact dmMonomialEndo_trivialAction_mul r Y l
      rw [h]
    have hQ : Q.map (s l) = derivedUnitAction (Z := Z) c (Q.obj (P.obj L)) :=
      dmStackDerivedPullback_map_splitTorusMonomial X hU hZ a.faceDrop l _
    erw [hM, hQ, ← Category.assoc, ← derivedUnitAction_naturality,
      Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    exact derivedUnitAction_comp (Z := Z) (σ₁ := c) (σ₂ := z l) (Q.obj (P.obj L))
  · intro l
    have hB : B.map (s l) = derivedUnitAction (Z := Z) (z l) (B.obj (P.obj L)) := by
      refine (dmStackDerivedPullback_map_splitTorusMonomial X hU hZ
        (a.assoc.vcomp a.actWhisker) l _).trans ?_
      rw [hb]
    erw [hB, ← Category.assoc, ← derivedUnitAction_naturality, Category.assoc,
      Iso.hom_inv_id_app_assoc]
    exact derivedUnitAction_naturality _
  · refine hij x.descentIso y.descentIso ?_ ?_ f
    · exact x.descentCocycle.trans
        (congrFun (actionGroupoidCocycleIso_eq S T.X hX _ a K hU _ hZ _ x.faceDropAction)
          x.descentIso)
    · exact y.descentCocycle.trans
        (congrFun (actionGroupoidCocycleIso_eq S T.X hX _ a L hU _ hZ _ y.faceDropAction)
          y.descentIso)

end HodgeAtoms
