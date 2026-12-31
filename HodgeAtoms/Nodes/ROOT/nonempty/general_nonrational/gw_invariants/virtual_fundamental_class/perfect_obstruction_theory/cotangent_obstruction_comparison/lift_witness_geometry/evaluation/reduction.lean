module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.closed

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem stableMapCurveModel_reduction
    {S Y : Scheme.{u}} (y : Y ⟶ S) {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    {T : Over S} (g : StackOver.Hom (schemeOverStack T) moduli)
    (model : StableMapCurveModel y p q F T g)
    {T' : Scheme.{u}} (i : T.left ⟶ T')
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (γ : Cell(schemeStack T.left, B; g.left.vcomp p, (schemeStackMap i).vcomp h'))
    (R' : SpaceRep q h') :
    let X' : AlgSpace.{u} := ⟨R'.space, R'.isAlgebraicSpace⟩
    let π' : X' ⟶ AlgSpace.ofScheme.obj T' := ObjectProperty.homMk R'.toBase
    let r' : StackInGroupoids.Hom (ofAlgSpace X') (twoFibreProductStack q h') :=
      R'.bicategoricalEquivalence.hom
    let eπ' : Cell(ofAlgSpace X', schemeStack T';
        r'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h'), algebraicSpaceStackMap π') :=
      R'.bicategoricalEquivalenceToBase
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    ∀ (j : model.X ⟶ X') (sq : IsPullback j model.π π' (AlgSpace.ofScheme.map i))
      (eC : Cell(ofAlgSpace model.X, C;
        ((algebraicSpaceStackMap j).vcomp r').vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h'),
        model.r.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g.left).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q)))),
      isGammaCoherentLiftSquare p q i g.left h' γ j model.π π' sq
        model.r r' model.eπ eπ' eC →
    let L := twoFibreProductLift.{u, u + 1, u, u + 1} p h' g.left (schemeStackMap i) γ
    let idT : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨𝟙 T.left⟩⟩
    let x := (L.app ⟨op T.left⟩).toFunctor.obj idT
    let a := (g.left.app ⟨op T.left⟩).toFunctor.obj idT
    let c : x.snd ≅ (⟨⟨i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T.left⟩) :=
      eqToIso (congrArg (fun f : T.left ⟶ T' => ULift.up (Discrete.mk f)) (Category.id_comp i))
    let ε := x.iso ≪≫ (h'.app ⟨op T.left⟩).toFunctor.mapIso c
    ∀ k : R'.space ⟶ yoneda.obj Y, j.hom ≫ k = model.f.hom ↔
    ∀ (W : Scheme.{u}) (w : W ⟶ T.left) (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T.left i a ε R' W w z hz).down.as = k.app (op W) z := by
  intro X' π' r' eπ' πU j sq eC hg L idT x a c ε k
  have val := stableMapInducedYPoint_closed y p q F g model i h' γ R' j sq eC hg
  constructor
  · intro hk W w z hz
    let Z : AlgSpace.ofScheme.obj W ⟶ X' := ObjectProperty.homMk (yonedaEquiv.symm z)
    have hZ : Z.hom.app (op W) (𝟙 W) = z :=
      (yonedaEquiv (X := W) (F := R'.space)).apply_symm_apply z
    have hw : R'.toBase.app (op W) z = w ≫ i :=
      congrArg (fun u : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩ => u.down.as) hz
    have he : Z ≫ π' = AlgSpace.ofScheme.map w ≫ AlgSpace.ofScheme.map i := by
      apply AlgSpace.toPresheaf.map_injective
      apply (yonedaEquiv (X := W) (F := yoneda.obj T')).injective
      change R'.toBase.app (op W) (Z.hom.app (op W) (𝟙 W)) = (𝟙 W ≫ w) ≫ i
      rw [hZ, hw, Category.id_comp]
    let d := sq.lift Z (AlgSpace.ofScheme.map w) he
    let s := d.hom.app (op W) (𝟙 W)
    have hj : j.hom.app (op W) s = z :=
      (congrArg (fun m : AlgSpace.ofScheme.obj W ⟶ X' => m.hom.app (op W) (𝟙 W))
        (sq.lift_fst Z (AlgSpace.ofScheme.map w) he)).trans hZ
    have hπ : model.π.hom.app (op W) s = w :=
      (congrArg (fun m : AlgSpace.ofScheme.obj W ⟶ AlgSpace.ofScheme.obj T.left =>
        m.hom.app (op W) (𝟙 W)) (sq.lift_snd Z (AlgSpace.ofScheme.map w) he)).trans
          (Category.id_comp w)
    revert hz
    rw [← hj]
    intro hz
    exact (val W s w hπ hz).trans (congrArg (fun m => m.app (op W) s) hk.symm)
  · intro hv
    apply presheaf_ext_yoneda
    intro W s
    let w := model.π.hom.app (op W) s
    let z := j.hom.app (op W) s
    have hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩) :=
      ULift.ext (Discrete.ext (congrArg (fun m : model.X ⟶ AlgSpace.ofScheme.obj T' =>
        m.hom.app (op W) s) sq.w))
    exact (hv W w z hz).symm.trans (val W s w rfl hz)

end HodgeAtoms.Stack
