module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.cone_consequences

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] uliftCategory

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A map between space models satisfying the base-change pasting condition
over a precomposed test map exhibits the pullback of algebraic spaces. -/
theorem isPullbackOfTwoFibreBaseChange
    {E K : StackInGroupoids.{u}} (f : StackInGroupoids.Hom E K)
    {U V : Scheme.{u}} (a : U ⟶ V) (g : StackInGroupoids.Hom (schemeStack V) K)
    {X Y : AlgSpace.{u}} (p : X ⟶ AlgSpace.ofScheme.obj U) (q : Y ⟶ AlgSpace.ofScheme.obj V)
    (r : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack f ((schemeStackMap a).vcomp g)))
    (t : StackInGroupoids.Hom (ofAlgSpace Y) (twoFibreProductStack f g))
    (er : Bicategory.Equivalence (ofAlgSpace X).toSchPseudofunctor
      (twoFibreProductStack f ((schemeStackMap a).vcomp g)).toSchPseudofunctor)
    (et : Bicategory.Equivalence (ofAlgSpace Y).toSchPseudofunctor
      (twoFibreProductStack f g).toSchPseudofunctor)
    (hr : r = er.hom) (ht : t = et.hom)
    (ep : Cell(ofAlgSpace X, schemeStack U; r.vcomp (TauCeti.Stack.twoFiberProduct.snd f ((schemeStackMap a).vcomp g)),
      algebraicSpaceStackMap p))
    (eq : Cell(ofAlgSpace Y, schemeStack V; t.vcomp (TauCeti.Stack.twoFiberProduct.snd f g), algebraicSpaceStackMap q))
    (c : X ⟶ Y) (w : c ≫ q = p ≫ AlgSpace.ofScheme.map a)
    (bc : isTwoFibreProductBaseChangeMap f ((schemeStackMap a).vcomp g) g a (Iso.refl _)
      p q r t ep eq c w) :
    IsPullback c p q (AlgSpace.ofScheme.map a) := by
  apply IsPullback.of_map AlgSpace.toPresheaf w
  apply IsPullback.of_forall_isPullback_app
  intro b
  let F := (f.app ⟨b⟩).toFunctor
  let G := (g.app ⟨b⟩).toFunctor
  let A := ((schemeStackMap a).app ⟨b⟩).toFunctor
  let R := (r.app ⟨b⟩).toFunctor
  let T := (t.app ⟨b⟩).toFunctor
  let j := (Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj U) b).symm
  let k := (Pseudofunctor.ofPresheaf.objEquiv.{u+1} (P := yoneda.obj V) b).symm
  have : R.IsEquivalence := by
    dsimp only [R]
    rw [hr]
    exact bicategoryEquivalence_app_isEquivalence er ⟨b⟩
  have : T.IsEquivalence := by
    dsimp only [T]
    rw [ht]
    exact bicategoryEquivalence_app_isEquivalence et ⟨b⟩
  have hw := congrArg (fun m : X ⟶ AlgSpace.ofScheme.obj V => m.hom.app b) w
  refine isPullbackOfDiscreteFibreModels F G A ?_
    (fun x y => inferInstanceAs (Subsingleton ((show ULift (Discrete _) from x).down ⟶
      (show ULift (Discrete _) from y).down)))
    (c.hom.app b) (p.hom.app b) (q.hom.app b) ((AlgSpace.ofScheme.map a).hom.app b)
    hw j j.injective k (fun _ => rfl)
    (fun x => R.obj (ULift.up (Discrete.mk x))) (fun y => T.obj (ULift.up (Discrete.mk y)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro s t' m
    exact j.symm.injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) m)
  · intro x
    exact j.symm.injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U)
      ((ep.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))))
  · intro y
    exact k.symm.injective (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V)
      ((eq.hom.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk y))))
  · intro x y m
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := X.obj) (R.preimage m)
  · intro x y m
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := Y.obj) (T.preimage m)
  · intro z
    exact ⟨(R.objPreimage z).down.as, ⟨(R.objObjPreimageIso z).hom⟩⟩
  · intro x
    rw [isTwoFibreProductBaseChangeMap_iff] at bc
    extract_lets rP₁ πP₁ rP₂ πP₂ cS ecT rhsCell at bc
    obtain ⟨ecE, h⟩ := bc
    let x₀ := ULift.up.{u+1} (Discrete.mk x)
    let e₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ecE ⟨b⟩)).app x₀
    let e₂ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ecT ⟨b⟩)).app x₀
    refine ⟨CategoricalPullback.mkIso e₁ e₂ ?_⟩
    let z := R.obj x₀
    let z' := T.obj (ULift.up (Discrete.mk (c.hom.app b x)))
    have h' := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x₀) h
    let l := (ecE.hom.as.app ⟨b⟩).toNatTrans.app x₀
    let d := (ecT.hom.as.app ⟨b⟩).toNatTrans.app x₀
    change F.map l ≫ 𝟙 _ ≫ z.iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ z'.iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ G.map d ≫ 𝟙 _ ≫ 𝟙 _ at h'
    have hl : e₁.hom = l :=
      congrArg (fun k => k.toNatTrans.app x₀)
        (Pseudofunctor.StrongTrans.isoApp_hom ecE ⟨b⟩)
    have hd : e₂.hom = d :=
      congrArg (fun k => k.toNatTrans.app x₀)
        (Pseudofunctor.StrongTrans.isoApp_hom ecT ⟨b⟩)
    have h₀ : F.map l ≫ z.iso.hom = z'.iso.hom ≫ G.map d := by
      simp only [Category.id_comp, Category.comp_id] at h'
      exact (congrArg (fun k => F.map l ≫ k) (Category.comp_id z.iso.hom).symm).trans h'
    exact (congrArg (fun k => F.map k ≫ z.iso.hom) hl).trans
      (h₀.trans (congrArg (fun k => z'.iso.hom ≫ G.map k) hd.symm))

end HodgeAtoms.Stack
