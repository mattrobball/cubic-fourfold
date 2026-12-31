module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map

import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence
import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.native_point_iso

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

open Pseudofunctor.CoGrothendieck (forget)

/-- A natural comparison between functors over the tests induces the canonical
identification on underlying test schemes. -/
theorem nativeModelBase_eq
    {D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {F G : D.CoGrothendieck ⥤ Scheme.{0}}
    (hF : F = forget D) (hG : G = forget D) (e : F ≅ G) (x : D.CoGrothendieck) :
    e.hom.app x = eqToHom (Functor.congr_obj (hF.trans hG.symm) x) := by
  rw [HodgeAtoms.forget_natIso_unique D ⟨eqToIso hF⟩ e (eqToIso (hF.trans hG.symm))]
  exact CategoryTheory.eqToHom_app (hF.trans hG.symm) x

set_option cleanup.letToHave false in
theorem nativeDomainIso_of_tests {Base : Scheme.{0}}
    {D : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}} :
  let r := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let S := TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj Q)
  let pr := map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj Q))
  ∀ (U V : D.CoGrothendieck ⥤ S.CoGrothendieck),
    U ⋙ Pseudofunctor.CoGrothendieck.forget S ⋙ Over.forget Base = Pseudofunctor.CoGrothendieck.forget D →
    V ⋙ Pseudofunctor.CoGrothendieck.forget S ⋙ Over.forget Base = Pseudofunctor.CoGrothendieck.forget D →
    (∀ x, HEq (U.obj x).fiber.fst.1.as.down (V.obj x).fiber.fst.1.as.down) →
    ∀ w : ∀ x, pr.obj (U.obj x) ⟶ pr.obj (V.obj x),
    (∃ ε : U ⋙ pr ≅ V ⋙ pr, ∀ x, ε.hom.app x = w x) →
    ∃ δ : U ≅ V, ∀ x, pr.map (δ.hom.app x) = w x := by
  intro r S pr U V hu hv hc w hw
  obtain ⟨ε, hε⟩ := hw
  have hp : pr.Faithful := by
    apply Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map
    intro T
    have hs : ((scalarProdSnd r X).app T).toFunctor.Faithful := by
      constructor
      intro x y a b hab
      exact Prod.ext (Subsingleton.elim _ _) hab
    exact CategoricalPullback.faithful_π₂
      (F := ((scalarProdSnd r X).app T).toFunctor)
      (G := ((totalStackProj Q).app T).toFunctor)
  let L := forget (totalStack Q) ⋙ Over.forget Base
  have hu' : (U ⋙ pr) ⋙ L = forget D := by
    unfold L pr
    rw [Functor.assoc, ← Functor.assoc (map _), Pseudofunctor.CoGrothendieck.map_comp_forget]
    exact hu
  have hv' : (V ⋙ pr) ⋙ L = forget D := by
    unfold L pr
    rw [Functor.assoc, ← Functor.assoc (map _), Pseudofunctor.CoGrothendieck.map_comp_forget]
    exact hv
  have lifts : ∀ x, ∃ t : U.obj x ≅ V.obj x, pr.map t.hom = ε.hom.app x := by
    intro x
    let e := ε.hom.app x
    have he : IsIso e := by unfold e; infer_instance
    have hbase : IsIso e.base := (forget (totalStack Q)).map_isIso e
    have hfiber := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso e
    have hb : (U.obj x).base.left = (V.obj x).base.left :=
      Functor.congr_obj (hu.trans hv.symm) x
    have hl : e.base.left = eqToHom hb :=
      nativeModelBase_eq hu' hv' (Functor.isoWhiskerRight ε L) x
    refine HodgeAtoms.exists_scalarPoint_iso (R := r) (totalStackProj Q)
      (b₂ := (U.obj x).base) (b₁ := (V.obj x).base)
      (U.obj x).fiber (V.obj x).fiber e hbase hfiber _ rfl ?_
    apply ULift.ext
    change _ = (Scheme.bigStructureSheaf Base).obj.map e.base.op
      (V.obj x).fiber.fst.1.as.down
    rw [Scheme.bigStructureSheaf_map, hl]
    have aux : ∀ {T T' : Scheme.{0}} (p : T = T') (a : Γ(T, ⊤)) (b : Γ(T', ⊤)),
        HEq a b → a = (eqToHom p).appTop b := by
      intro T T' p a b heq
      subst T'
      simpa using eq_of_heq heq
    exact aux hb _ _ (hc x)
  choose t ht using lifts
  refine ⟨NatIso.ofComponents t ?_, fun x => (ht x).trans (hε x)⟩
  intro x y k
  apply pr.map_injective
  rw [Functor.map_comp, Functor.map_comp, ht, ht]
  exact ε.hom.naturality k

set_option cleanup.letToHave false in
theorem nativeLift_scalarCoordinate {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
    {N : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    (A : Cones.PointedContractingA1Action Y N πN p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
    ∀ {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P),
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
  ∀ x : (actionDomain Y N πN p).CoGrothendieck,
    HEq (ca.domain.functor.obj x).fiber.fst.1.as.down
      (x.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)) := by
  intro R P a LP ca x
  let r := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let L := forget (scalarProdPseudofunctor r X) ⋙ Over.forget Base
  let fst := map (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)
  let fst' := map (TauCeti.Stack.twoFiberProduct.fst.{2, 1, 0, 1}
    (scalarProdSnd r X) (totalStackProj P))
  have hl : (fst ⋙ ca.scalars.functor) ⋙ L = forget (actionDomain Y N πN p) := by
    exact congrArg (fun H => fst ⋙ H) ca.scalarsOverTests
  have hr : (ca.domain.functor ⋙ fst') ⋙ L = forget (actionDomain Y N πN p) := by
    unfold L fst'
    rw [Functor.assoc, ← Functor.assoc (map _), Pseudofunctor.CoGrothendieck.map_comp_forget]
    exact ca.domainOverTests
  let e := ca.scalarProjection.hom.app x
  let u := ca.scalars.functor.obj (fst.obj x)
  let v := ca.domain.functor.obj x
  have hb : u.base.left = v.base.left := Functor.congr_obj (hl.trans hr.symm) x
  have he : e.base.left = eqToHom hb :=
    nativeModelBase_eq hl hr (Functor.isoWhiskerRight ca.scalarProjection L) x
  have hsc : u.fiber.1.as = r.map e.base.op v.fiber.fst.1.as :=
    Discrete.eq_of_hom e.fiber.1
  have hval : u.fiber.1.as.down = (Scheme.bigStructureSheaf Base).obj.map e.base.op
      v.fiber.fst.1.as.down := congrArg ULift.down hsc
  rw [Scheme.bigStructureSheaf_map, he] at hval
  have aux : ∀ {T T' : Scheme.{0}} (p : T = T') (b : Γ(T', ⊤)),
      HEq ((eqToHom p).appTop b) b := by
    intro T T' p b
    subst T'
    simp
  have huv := (heq_of_eq hval).trans (aux hb _)
  have hs : u.base.left = x.base := Functor.congr_obj hl x
  have hh : hs ▸ u.fiber.1.as.down =
      x.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) := ca.coordinate (fst.obj x)
  have cast : ∀ {T T' : Scheme.{0}} (p : T = T') (b : Γ(T, ⊤)),
      HEq b (p ▸ b : Γ(T', ⊤)) := by
    intro T T' p b
    subst T'
    rfl
  exact huv.symm.trans ((cast hs u.fiber.1.as.down).trans (heq_of_eq hh))

end HodgeAtoms.Stack
