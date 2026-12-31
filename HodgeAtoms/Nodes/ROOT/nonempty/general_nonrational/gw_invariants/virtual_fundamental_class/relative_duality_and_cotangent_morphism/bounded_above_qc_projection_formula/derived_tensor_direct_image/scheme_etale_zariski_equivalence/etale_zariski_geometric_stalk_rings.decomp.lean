module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.Algebra.Category.Ring.Colimits
public import TauCeti.RingTheory.StrictHenselization.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.«etale_zariski_geometric_stalk_rings.lifts»
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.is_etale_chart_germ_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.Topology.Sheaves.Points
import StacksFrontier.CategoryTheory.Sites.Point.UniverseChange
import StacksFrontier.CategoryTheory.Sites.Point.UliftFiber
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleStalkFunctor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackGerm
import StacksFrontier.CategoryTheory.Sites.Point.OpensPointFiberStalk
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkTensor
import TauCeti.Algebra.Category.Ring.ULift

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An étale chart object is determined by its algebraic space and its chart. -/
theorem etaleObjExt {Y : SchPseudofunctor.{u}} {a b : AlgebraicSpaceEtaleObject Y}
    (hV : a.V = b.V) (hv : HEq a.v b.v) : a = b := by
  cases a; cases b
  cases hV
  obtain rfl := eq_of_heq hv
  rfl

/-- Etale stalk ring at a geometric point of `schemeStack X`, via the identity-chart
specialisation of the chart stalk isomorphism: the germ rule for represented sections. -/
@[blueprint "etale_zariski_geometric_stalk_rings_etale_stalk_ring"]
theorem geometricStalkEtaleStalkRing (X : Scheme.{u})
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (schemeStack X).toSchPseudofunctor))
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X))
    (hy : p.fiber ≅ geometricPointEtaleFiber y.point)
    (x : X)
    (hx : x = (pt (yoneda.obj X)
      ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of y.K))))))).base
        (IsLocalRing.closedPoint y.K)) :
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v
      chart.isEtale
    let B := structureSheaf (schemeStack X).toSchPseudofunctor
    ∃ j : (p.presheafFiber (A := RingCat.{u + 1})).obj B.obj ≃+*
        TauCeti.StrictHenselization.algebra (X.presheaf.stalk x)
          (SeparableClosure (IsLocalRing.ResidueField (X.presheaf.stalk x))),
      ∀ (U' : X.Opens) (htU : x ∈ U') (w : p.fiber.obj (G.obj U'))
        (s : ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj (op (G.obj U')))),
        j (p.toPresheafFiber (G.obj U') w B.obj
          (((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
            (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op (G.obj U'))).hom s)) =
          algebraMap (X.presheaf.stalk x) _
            ((X.presheaf.germ U' x htU).hom
              (U'.topIso.hom ((representedGlobalSectionsEvaluation U'.toScheme) s))) := by
  classical
  let T : Scheme.{u} := Spec (CommRingCat.of y.K)
  let tX : T ⟶ X := pt (yoneda.obj X)
    ((y.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))
  let ξ : ↥T := IsLocalRing.closedPoint y.K
  have hx' : x = tX.base ξ := hx
  let b : (schemeStack X).Hom (schemeStack X) :=
    Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor
  have hb : IsRepresentableWith (HoldsViaSome @Etale) b := by
    have h := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale
    rw [schemeEtaleComparisonFunctor_id_obj_v] at h
    exact h
  have ηT : (b.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk tX)) ≅
      (y.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) :=
    eqToIso rfl
  obtain ⟨ξ', y', hty', ι, ic, lam, hGerm, hiι, -, -⟩ :=
    stackEtaleStalkIso_of_chart (schemeStack_isDeligneMumford X) p y hy X b hb tX ηT
  have hξ : ξ' = ξ := Subsingleton.elim _ _
  subst hξ
  have hy' : x = y' := by
    rw [← hty']
    exact hx'
  subst hy'
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v
    chart.isEtale
  let S : Sheaf (etaleTopology (schemeStack X).toSchPseudofunctor) CommRingCat.{u + 1} :=
    structureSheafCommRing (schemeStack X).toSchPseudofunctor
  have hchartv : chart.v =
      Pseudofunctor.StrongTrans.id (schemeStack X).toSchPseudofunctor :=
    schemeEtaleComparisonFunctor_id_obj_v X
  have hFv : ∀ U' : X.Opens, (G.obj U').v =
      (ofPresheafHom (yoneda.map U'.ι)).vcomp b := by
    intro U'
    have h1 : (G.obj U').v = (ofPresheafHom (yoneda.map U'.ι)).vcomp chart.v :=
      zariskiRestrictionObj_v (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale U'
    rw [h1, hchartv]
  have hFV : ∀ U' : X.Opens, (G.obj U').V = AlgSpace.ofScheme.obj U'.toScheme :=
    fun U' => zariskiRestrictionObj_V (schemeStack X).toSchPseudofunctor X chart.v
      chart.isEtale U'
  have hCeq : ∀ (U' : X.Opens)
      (hW : IsRepresentableWith (HoldsViaSome @Etale)
        ((ofPresheafHom (yoneda.map U'.ι)).vcomp b)),
      (⟨AlgSpace.ofScheme.obj U'.toScheme,
        (ofPresheafHom (yoneda.map U'.ι)).vcomp b, hW⟩ :
        AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor) = G.obj U' :=
    fun U' hW => etaleObjExt (hFV U').symm (by rw [hFv U']; rfl)
  haveI : IsIso (p.presheafFiber.map
      (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
        (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))) := inferInstance
  haveI : IsIso (p.presheafFiber.map
      (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
        (structurePresheaf (schemeStack X).toSchPseudofunctor))) := inferInstance
  set jiso : p.presheafFiber.obj (structureSheaf (schemeStack X).toSchPseudofunctor).obj ≅
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).obj
        ((p.sheafFiber (A := CommRingCat.{u + 1})).obj S) :=
    (asIso (p.presheafFiber.map (toSheafify _ _))).symm ≪≫
      Stacks.commRingPresheafFiberIso p (structurePresheaf (schemeStack X).toSchPseudofunctor) ≪≫
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).mapIso
        ((asIso (p.presheafFiber.map (toSheafify _ _))).trans
          ((p.sheafToPresheafCompPresheafFiberIso).app S)) with hjiso
  refine ⟨jiso.ringCatIsoToRingEquiv.trans ic, ?_⟩
  intro U' htU w s
  have hW : IsRepresentableWith (HoldsViaSome @Etale)
      ((ofPresheafHom (yoneda.map U'.ι)).vcomp b) := by
    have h := (G.obj U').isEtale
    rw [hFv U'] at h
    exact h
  have hobj : (geometricPointEtaleFiber y.point).obj (G.obj U') =
      geometricPointEtaleFiberValue y.point (G.obj U') := by
    rw [geometricPointEtaleFiber_eq_functor]
  haveI : Subsingleton (geometricPointEtaleFiberValue y.point (G.obj U')) :=
    geometricPointZariskiLift_subsingleton X y U'
  set zw : geometricPointEtaleFiberValue y.point (G.obj U') :=
    cast hobj (hy.hom.app (G.obj U') w) with hzwdef
  let l : T ⟶ U'.toScheme := pt (yoneda.obj U'.toScheme) zw.snd
  have hl : l ≫ U'.ι = tX :=
    geometricPointZariskiLift_snd_comp X y U' zw
  have hyl : U'.ι (l ξ) = x := by
    have h := congrArg (fun f : T ⟶ X => f.base ξ) hl
    rw [← hx'] at h
    exact h
  set f : ↥(X.presheaf.obj (op U')) :=
    U'.topIso.hom ((representedGlobalSectionsEvaluation U'.toScheme) s) with hfdef
  set srep : ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj (op (G.obj U'))) :=
    (representedGlobalSectionsEvaluation U'.toScheme).symm (U'.topIso.inv.hom f) with hsrepdef
  have hsrep : srep = s := by
    rw [hsrepdef, hfdef]
    have h1 : U'.topIso.inv.hom (U'.topIso.hom
        ((representedGlobalSectionsEvaluation U'.toScheme) s)) =
        (representedGlobalSectionsEvaluation U'.toScheme) s := by
      exact Iso.hom_inv_id_apply U'.topIso _
    rw [h1]
    exact (representedGlobalSectionsEvaluation U'.toScheme).symm_apply_apply s
  rw [IsEtaleChartGermAt_def] at hGerm
  have hhyp : (U'.ι.stalkMap (l ξ)).hom
        (cast (congrArg (fun v => ↥(X.presheaf.stalk v)) hyl.symm)
          ((X.presheaf.germ U' x htU).hom f)) =
      (U'.toScheme.presheaf.germ ⊤ (l ξ) (by trivial)).hom
        (srep.1 ((yoneda.obj U'.toScheme).elementsMk (op U'.toScheme) (𝟙 U'.toScheme))) :=
    chartGermOpensGermCondition U' htU f _ rfl (l ξ) hyl
  have hιa := hGerm U'.toScheme U'.ι l hl hyl hW srep
    ((X.presheaf.germ U' x htU).hom f) hhyp
  haveI : Subsingleton ((geometricPointEtaleFiber y.point).obj (G.obj U')) := by
    rw [hobj]
    exact geometricPointZariskiLift_subsingleton X y U'
  have hqw : hy.inv.app (G.obj U')
      (cast (congrArg (fun F => F.obj (G.obj U'))
        (geometricPointEtaleFiber_eq_functor y.point)).symm
        (⟨Discrete.mk (), ULift.up (Discrete.mk l),
          ηT.symm ≪≫ (b.app ⟨op T⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) hl.symm))⟩ :
          geometricPointEtaleFiberValue y.point (G.obj U'))) = w := by
    have hz : (⟨Discrete.mk (), ULift.up (Discrete.mk l),
          ηT.symm ≪≫ (b.app ⟨op T⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun k => ULift.up (Discrete.mk k)) hl.symm))⟩ :
          geometricPointEtaleFiberValue y.point (G.obj U')) = zw :=
      Subsingleton.elim _ _
    rw [hz]
    have hc : cast (congrArg (fun F => F.obj (G.obj U'))
        (geometricPointEtaleFiber_eq_functor y.point)).symm zw =
        hy.hom.app (G.obj U') w := Subsingleton.elim _ _
    rw [hc]
    simp [← NatTrans.comp_apply, hy.inv_hom_id]
  have hkey : ∀ (C' : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)
      (hC : C' = G.obj U') (q' : p.fiber.obj C')
      (s' : ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj (op C'))),
      (p.toPresheafFiber C' q' S.obj).hom
          (((toSheafify _ (structurePresheaf _)).app (op C')).hom s') =
        (p.toPresheafFiber (G.obj U')
          (cast (congrArg (fun C'' => p.fiber.obj C'') hC) q') S.obj).hom
          (((toSheafify _ (structurePresheaf _)).app (op (G.obj U'))).hom
            (cast (congrArg (fun C'' =>
              ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj (op C'')))
              hC) s')) := by
    intro C' hC q' s'
    subst hC
    rfl
  haveI : Subsingleton (p.fiber.obj (G.obj U')) := by
    constructor
    intro a1 a2
    have hinj : Function.Injective (hy.hom.app (G.obj U')) :=
      Function.LeftInverse.injective (g := hy.inv.app (G.obj U')) (fun a => by
        simp [← NatTrans.comp_apply, hy.hom_inv_id])
    exact hinj (Subsingleton.elim _ _)
  have hqeq : ∀ q' : p.fiber.obj (G.obj U'), q' = w :=
    fun q' => Subsingleton.elim _ _
  have hcasts : cast (congrArg (fun C'' =>
        ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj (op C'')))
        (hCeq U' hW)) srep = s := by
    have h2 : (congrArg (fun C'' =>
          ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj (op C'')))
          (hCeq U' hW)) =
        (rfl : ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj
          (op (⟨AlgSpace.ofScheme.obj U'.toScheme,
            (ofPresheafHom (yoneda.map U'.ι)).vcomp b, hW⟩ :
            AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor))) =
        ↥((structurePresheaf (schemeStack X).toSchPseudofunctor).obj (op (G.obj U')))) :=
      proof_irrel _ _
    rw [h2]
    exact hsrep
  rw [hkey _ (hCeq U' hW) _ srep] at hιa
  simp only [hqeq, hcasts] at hιa
  have happ : ∀ a : ↥(p.presheafFiber.obj (structureSheaf _).obj),
      (jiso.ringCatIsoToRingEquiv.trans ic) a =
        ic (jiso.hom.hom a) := fun a => rfl
  rw [happ]
  have e1 : p.toPresheafFiber (G.obj U') w (structureSheaf (schemeStack X).toSchPseudofunctor).obj
        (((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op (G.obj U'))) srep) =
      p.presheafFiber.map (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1}))
        (p.toPresheafFiber (G.obj U') w
          (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) srep) := by
    have h2 := DFunLike.congr_fun (congrArg (fun ψ => ψ.hom)
      (p.toPresheafFiber_naturality (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
        (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})) (G.obj U') w)) srep
    exact h2.symm
  have e2 : (Stacks.commRingPresheafFiberIso p
        (structurePresheaf (schemeStack X).toSchPseudofunctor)).hom.hom
      (p.toPresheafFiber (G.obj U') w
        ((structurePresheaf (schemeStack X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) srep) =
      (p.toPresheafFiber (G.obj U') w
        (structurePresheaf (schemeStack X).toSchPseudofunctor)).hom srep :=
    Stacks.commRingPresheafFiberIso_hom_toPresheafFiber p _ _ _ _
  have e3 : (p.presheafFiber.map
        (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structurePresheaf (schemeStack X).toSchPseudofunctor))).hom
      ((p.toPresheafFiber (G.obj U') w
        (structurePresheaf (schemeStack X).toSchPseudofunctor)).hom srep) =
      ((p.toPresheafFiber (G.obj U') w
        (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj).hom
        (((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
            (op (G.obj U'))).hom srep)) := by
    simp [structureSheafCommRing, CategoryTheory.sheafify]
    rfl
  have step1 : jiso.hom.hom
        (p.toPresheafFiber (G.obj U') w
          (structureSheaf (schemeStack X).toSchPseudofunctor).obj
          (((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
            (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
              forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op (G.obj U'))).hom s)) =
      ((p.toPresheafFiber (G.obj U') w S.obj).hom
        (((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
            (op (G.obj U'))).hom srep)) := by
    simp [hjiso, ← hsrep,
      CategoryTheory.GrothendieckTopology.Point.sheafToPresheafCompPresheafFiberIso]
    show (((asIso (p.presheafFiber.map
        (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
            forget₂ CommRingCat.{u + 1} RingCat.{u + 1})))).inv ≫
      (Stacks.commRingPresheafFiberIso p
        (structurePresheaf (schemeStack X).toSchPseudofunctor)).hom ≫
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).map
        (((asIso (p.presheafFiber.map
            (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
              (structurePresheaf (schemeStack X).toSchPseudofunctor)))).trans
          ((p.sheafToPresheafCompPresheafFiberIso).app S)).hom)).hom _ =
      ((p.toPresheafFiber (G.obj U') w S.obj).hom
        (((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
          (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
            (op (G.obj U'))).hom srep)))
    simp only [RingCat.hom_comp, RingHom.comp_apply]
    have hcoe : (((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
        (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op (G.obj U'))).hom srep) =
        ((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
        (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op (G.obj U'))) srep := rfl
    rw [hcoe, e1]
    first
      | (simp only [RingHom.comp_apply, asIso_inv, Iso.inv_hom_id_apply, e2, e3]; done)
      | (simp only [RingHom.comp_apply, asIso_inv, Iso.inv_hom_id_apply, e2, e3]; rfl)
      | (simp [e2, e3]; done)
      | (rw [RingHom.comp_apply, RingHom.comp_apply]
         have hinv := DFunLike.congr_fun (congrArg (fun ψ => RingCat.Hom.hom ψ)
           (asIso (p.presheafFiber.map
             (toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
               (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
                 forget₂ CommRingCat.{u + 1} RingCat.{u + 1})))).hom_inv_id)
           ((p.toPresheafFiber (G.obj U') w
             (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
               forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).hom srep)
         simp only [RingCat.hom_comp, RingHom.comp_apply, RingCat.hom_id, RingHom.id_apply,
           asIso_hom] at hinv
         rw [hinv, e2]
         first
           | (simp only [CategoryTheory.GrothendieckTopology.Point.sheafToPresheafCompPresheafFiberIso,
               Iso.trans_hom, asIso_hom, Iso.app_hom, Iso.refl_hom, NatTrans.id_app,
               Category.comp_id]
              exact e3)
           | (simp only [CategoryTheory.GrothendieckTopology.Point.sheafToPresheafCompPresheafFiberIso,
               Iso.trans_hom, asIso_hom, Iso.app_hom, Iso.refl_hom, NatTrans.id_app,
               CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply]
              exact e3)
           | (convert e3 using 2))
  rw [← hsrep] at hιa
  rw [step1, ← hιa]
  have h := DFunLike.congr_fun hiι ((X.presheaf.germ U' x htU).hom f)
  simpa using h

/-- The Zariski point obtained from a geometric point: comap of the ulifted Zariski
point along the equivalence of opens, identified with the composed etale fiber. -/
@[blueprint "etale_zariski_geometric_stalk_rings_zariski_point"]
theorem geometricStalkZariskiPoint (X : Scheme.{u})
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (schemeStack X).toSchPseudofunctor))
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X))
    (hy : p.fiber ≅ geometricPointEtaleFiber y.point) :
    let E : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let F := E.inverse ⋙ zariskiRestrictionSiteFunctor
      (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    ∃ (x : X) (q : GrothendieckTopology.Point.{u + 1}
        (E.inverse.inducedTopology (Opens.grothendieckTopology X)))
      (e : q.fiber ≅ F ⋙ p.fiber),
      x = (pt (yoneda.obj X)
        ((y.point.app ⟨op (Spec (CommRingCat.of y.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of y.K))))))).base
          (IsLocalRing.closedPoint y.K) ∧
        (∀ U : AsSmall.{u + 1} X.Opens, Nonempty (q.fiber.obj U) ↔ x ∈ E.inverse.obj U) ∧
        (∀ U : AsSmall.{u + 1} X.Opens, Subsingleton ((F ⋙ p.fiber).obj U)) ∧
        (∀ U : AsSmall.{u + 1} X.Opens, Subsingleton (q.fiber.obj U)) := by
  classical
  let T : Scheme.{u} := Spec (CommRingCat.of y.K)
  let tX : T ⟶ X := pt (yoneda.obj X)
    ((y.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))
  let x : X := tX.base (IsLocalRing.closedPoint y.K)
  let E : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v
    chart.isEtale
  let F := E.inverse ⋙ G
  have hSub : ∀ U' : X.Opens, Subsingleton (geometricPointEtaleFiberValue y.point (G.obj U')) :=
    fun U' => geometricPointZariskiLift_subsingleton X y U'
  have hExists : ∀ U' : X.Opens,
      Nonempty (geometricPointEtaleFiberValue y.point (G.obj U')) ↔ x ∈ U' :=
    fun U' => geometricPointZariskiLift_nonempty_iff X y U'
  have hobj : ∀ C : AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor,
      (geometricPointEtaleFiber y.point).obj C =
        geometricPointEtaleFiberValue y.point C := fun C => by
    rw [geometricPointEtaleFiber_eq_functor]
  have hpsub : ∀ U : AsSmall.{u + 1} X.Opens, Subsingleton ((F ⋙ p.fiber).obj U) := by
    intro U
    haveI : Subsingleton ((geometricPointEtaleFiber y.point).obj (G.obj (E.inverse.obj U))) := by
      rw [hobj]
      exact hSub _
    constructor
    intro a b
    have hinj : Function.Injective (hy.hom.app (G.obj (E.inverse.obj U))) :=
      Function.LeftInverse.injective (g := hy.inv.app (G.obj (E.inverse.obj U))) (fun a => by
        simp [← NatTrans.comp_apply, hy.hom_inv_id])
    exact hinj (Subsingleton.elim _ _)
  let Φ0 : (Opens.grothendieckTopology X).Point.{u} := Opens.pointGrothendieckTopology x
  let Φx : (Opens.grothendieckTopology X).Point.{u + 1} := (Stacks.CategoryTheory.GrothendieckTopology.Point.ulift.{u + 1} Φ0)
  haveI : CategoryTheory.RepresentablyFlat E.inverse := inferInstance
  haveI : InitiallySmall (E.inverse ⋙ Φx.fiber).Elements :=
    initiallySmall_of_essentiallySmall _
  have hcov : CoverPreserving (E.inverse.inducedTopology (Opens.grothendieckTopology X))
      (Opens.grothendieckTopology X) E.inverse :=
    Functor.isContinuous_iff_coverPreserving.mp inferInstance
  let q : GrothendieckTopology.Point.{u + 1}
      (E.inverse.inducedTopology (Opens.grothendieckTopology X)) :=
    Φx.comap E.inverse hcov
  have hqobj : ∀ U : AsSmall.{u + 1} X.Opens,
      q.fiber.obj U = ULift.{u + 1} (ULift.{u} (PLift (x ∈ E.inverse.obj U))) :=
    fun U => rfl
  have hqSub : ∀ U : AsSmall.{u + 1} X.Opens, Subsingleton (q.fiber.obj U) := by
    intro U
    rw [hqobj]
    infer_instance
  have hqNonempty : ∀ U : AsSmall.{u + 1} X.Opens,
      Nonempty (q.fiber.obj U) ↔ x ∈ E.inverse.obj U := by
    intro U
    rw [hqobj]
    constructor
    · rintro ⟨⟨⟨h⟩⟩⟩
      exact h.down
    · intro h
      exact ⟨⟨⟨⟨h⟩⟩⟩⟩
  have hequiv : ∀ U : AsSmall.{u + 1} X.Opens, q.fiber.obj U ≃ (F ⋙ p.fiber).obj U := by
    intro U
    haveI := hqSub U
    haveI := hpsub U
    by_cases hU : x ∈ E.inverse.obj U
    · have hqne : Nonempty (q.fiber.obj U) := (hqNonempty U).mpr hU
      have hpne : Nonempty ((F ⋙ p.fiber).obj U) := by
        obtain ⟨w⟩ := (hExists (E.inverse.obj U)).mpr hU
        exact ⟨hy.inv.app _ (cast (hobj _).symm w)⟩
      exact equivOfSubsingletonOfSubsingleton (fun _ => hpne.some) (fun _ => hqne.some)
    · haveI : IsEmpty (q.fiber.obj U) := ⟨fun a => hU ((hqNonempty U).mp ⟨a⟩)⟩
      haveI : IsEmpty ((F ⋙ p.fiber).obj U) :=
        ⟨fun a => hU ((hExists (E.inverse.obj U)).mp ⟨cast (hobj _) (hy.hom.app _ a)⟩)⟩
      exact Equiv.equivOfIsEmpty _ _
  let e : q.fiber ≅ F ⋙ p.fiber :=
    NatIso.ofComponents (fun U => (hequiv U).toIso) (by
      intro U V f
      ext z
      haveI := hpsub V
      exact Subsingleton.elim _ _)
  exact ⟨x, q, e, rfl, hqNonempty, hpsub, hqSub⟩

/-- Zariski stalk ring at the point obtained from a geometric point: germs of
sheafified presheaf sections map to germs of the underlying sections. -/
@[blueprint "etale_zariski_geometric_stalk_rings_zariski_stalk_ring"]
theorem geometricStalkZariskiStalkRing (X : Scheme.{u}) (x : X)
    (q : GrothendieckTopology.Point.{u + 1}
      ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
        (Opens.grothendieckTopology X)))
    (hq : ∀ U : AsSmall.{u + 1} X.Opens, Nonempty (q.fiber.obj U) ↔
      x ∈ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.obj U)
    (hsub : ∀ U : AsSmall.{u + 1} X.Opens, Subsingleton (q.fiber.obj U)) :
    let E : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let J := E.inverse.inducedTopology (Opens.grothendieckTopology X)
    let P : (AsSmall.{u + 1} X.Opens)ᵒᵖ ⥤ RingCat.{u + 1} :=
      E.inverse.op ⋙ X.ringCatSheaf.obj ⋙
        ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
           map := fun f => RingCat.ofHom
             (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
           map_id := by intro R; ext a; rfl
           map_comp := by intro R S T f g; ext a; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})
    let A := zariskiLiftedStructureSheaf.{u, u + 1} X
    ∃ i : (q.presheafFiber (A := RingCat.{u + 1})).obj A.obj ≃+* X.presheaf.stalk x,
      ∀ (U : AsSmall.{u + 1} X.Opens) (t : q.fiber.obj U) (a0 : ↥(P.obj (op U))),
        i (q.toPresheafFiber U t A.obj (((toSheafify J P).app (op U)).hom a0)) =
          (X.presheaf.germ (E.inverse.obj U) x ((hq U).mp ⟨t⟩)).hom a0.down := by
  classical
  let E : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let J := E.inverse.inducedTopology (Opens.grothendieckTopology X)
  let Q : (AsSmall.{u + 1} X.Opens)ᵒᵖ ⥤ CommRingCat.{u + 1} :=
    E.inverse.op ⋙ X.presheaf ⋙ CommRingCat.uliftFunctor.{u + 1, u}
  let P : (AsSmall.{u + 1} X.Opens)ᵒᵖ ⥤ RingCat.{u + 1} :=
    E.inverse.op ⋙ X.ringCatSheaf.obj ⋙
      ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
         map := fun f => RingCat.ofHom
           (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
         map_id := by intro R; ext a; rfl
         map_comp := by intro R S T f g; ext a; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})
  let A := zariskiLiftedStructureSheaf.{u, u + 1} X
  let ePQ : P ≅ Q ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1} :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  let D : (OpenNhds x)ᵒᵖ ⥤ CommRingCat.{u} := (OpenNhds.inclusion x).op ⋙ X.presheaf
  let hc : Limits.IsColimit
      (CommRingCat.uliftFunctor.{u + 1, u}.mapCocone (Limits.colimit.cocone D)) :=
    Limits.isColimitOfPreserves CommRingCat.uliftFunctor.{u + 1, u} (Limits.colimit.isColimit D)
  let homC : (q.presheafFiber (A := CommRingCat.{u + 1})).obj Q ⟶
      CommRingCat.uliftFunctor.{u + 1, u}.obj (X.presheaf.stalk x) :=
    q.presheafFiberDesc
      (fun U t => CommRingCat.uliftFunctor.{u + 1, u}.map
        (X.presheaf.germ (E.inverse.obj U) x ((hq U).mp ⟨t⟩)))
      (fun U V g t => by
        dsimp only [Q, Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map]
        rw [← Functor.map_comp, X.presheaf.germ_res])
  let invCocone : Limits.Cocone (D ⋙ CommRingCat.uliftFunctor.{u + 1, u}) :=
    Limits.Cocone.mk ((q.presheafFiber (A := CommRingCat.{u + 1})).obj Q)
      { app := fun U =>
          q.toPresheafFiber (E.functor.obj (unop U).val)
            ((hq (E.functor.obj (unop U).val)).mpr (unop U).property).some Q
        naturality := fun U V g => by
          dsimp only [D, Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
            Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
          let tV := ((hq (E.functor.obj (unop V).val)).mpr (unop V).property).some
          let tU := ((hq (E.functor.obj (unop U).val)).mpr (unop U).property).some
          haveI := hsub (E.functor.obj (unop U).val)
          let g' := E.functor.map ((OpenNhds.inclusion x).map g.unop)
          have ht : q.fiber.map g' tV = tU := Subsingleton.elim _ _
          have hw := q.toPresheafFiber_w g' tV Q
          rw [ht] at hw
          exact hw }
  let invC : CommRingCat.uliftFunctor.{u + 1, u}.obj (X.presheaf.stalk x) ⟶
      (q.presheafFiber (A := CommRingCat.{u + 1})).obj Q :=
    hc.desc invCocone
  let isoC : (q.presheafFiber (A := CommRingCat.{u + 1})).obj Q ≅
      CommRingCat.uliftFunctor.{u + 1, u}.obj (X.presheaf.stalk x) :=
    { hom := homC
      inv := invC
      hom_inv_id := by
        refine q.presheafFiber_hom_ext fun U t => ?_
        rw [Category.comp_id, ← Category.assoc]
        have h1 : q.toPresheafFiber U t Q ≫ homC =
            CommRingCat.uliftFunctor.{u + 1, u}.map
              (X.presheaf.germ (E.inverse.obj U) x ((hq U).mp ⟨t⟩)) :=
          q.toPresheafFiber_presheafFiberDesc _ _ U t
        rw [h1]
        have h2 : CommRingCat.uliftFunctor.{u + 1, u}.map
            (X.presheaf.germ (E.inverse.obj U) x ((hq U).mp ⟨t⟩)) ≫ invC =
            q.toPresheafFiber (E.functor.obj (E.inverse.obj U))
              ((hq (E.functor.obj (E.inverse.obj U))).mpr ((hq U).mp ⟨t⟩)).some Q :=
          hc.fac invCocone (op ⟨E.inverse.obj U, (hq U).mp ⟨t⟩⟩)
        rw [h2]
        haveI := hsub U
        have ht : ((hq (E.functor.obj (E.inverse.obj U))).mpr ((hq U).mp ⟨t⟩)).some = t :=
          Subsingleton.elim _ _
        exact congrArg (fun s => q.toPresheafFiber U s Q) ht
      inv_hom_id := by
        refine hc.hom_ext fun W => ?_
        have h1 : CommRingCat.uliftFunctor.{u + 1, u}.map (Limits.colimit.ι D W) ≫ invC =
            q.toPresheafFiber (E.functor.obj (unop W).val)
              ((hq (E.functor.obj (unop W).val)).mpr (unop W).property).some Q :=
          hc.fac invCocone W
        change CommRingCat.uliftFunctor.{u + 1, u}.map (Limits.colimit.ι D W) ≫ invC ≫ homC =
          CommRingCat.uliftFunctor.{u + 1, u}.map (Limits.colimit.ι D W) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, h1]
        exact q.toPresheafFiber_presheafFiberDesc _ _ _ _ }
  haveI : IsIso ((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P)) := inferInstance
  let isoR : (q.presheafFiber (A := RingCat.{u + 1})).obj A.obj ≅
      RingCat.of (ULift.{u + 1} (X.presheaf.stalk x)) :=
    (asIso ((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P))).symm ≪≫
      (q.presheafFiber (A := RingCat.{u + 1})).mapIso ePQ ≪≫
      Stacks.commRingPresheafFiberIso q Q ≪≫
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).mapIso isoC
  refine ⟨isoR.ringCatIsoToRingEquiv.trans ULift.ringEquiv, ?_⟩
  intro U t a0
  change (isoR.hom.hom (q.toPresheafFiber U t A.obj (((toSheafify J P).app (op U)).hom a0))).down = _
  have e1 : (q.toPresheafFiber U t A.obj).hom (((toSheafify J P).app (op U)).hom a0) =
      ((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P)).hom
        ((q.toPresheafFiber U t P).hom a0) :=
    (DFunLike.congr_fun (congrArg (fun ψ => ψ.hom)
      (q.toPresheafFiber_naturality (toSheafify J P) U t)) a0).symm
  have e2 : (Stacks.commRingPresheafFiberIso q Q).hom.hom
      ((q.toPresheafFiber U t (Q ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).hom a0) =
      (q.toPresheafFiber U t Q).hom a0 :=
    Stacks.commRingPresheafFiberIso_hom_toPresheafFiber q Q U t a0
  have e3 : homC.hom ((q.toPresheafFiber U t Q).hom a0) =
      (CommRingCat.uliftFunctor.{u + 1, u}.map
        (X.presheaf.germ (E.inverse.obj U) x ((hq U).mp ⟨t⟩))).hom a0 := by
    have h1 : q.toPresheafFiber U t Q ≫ homC =
        CommRingCat.uliftFunctor.{u + 1, u}.map
          (X.presheaf.germ (E.inverse.obj U) x ((hq U).mp ⟨t⟩)) :=
      q.toPresheafFiber_presheafFiberDesc _ _ U t
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) a0
  have happly : ∀ z, isoR.hom.hom z =
      ((forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).map isoC.hom).hom
        ((Stacks.commRingPresheafFiberIso q Q).hom.hom
          (((q.presheafFiber (A := RingCat.{u + 1})).map ePQ.hom).hom
            ((asIso ((q.presheafFiber (A := RingCat.{u + 1})).map
              (toSheafify J P))).inv.hom z))) := fun z => rfl
  rw [happly]
  have h0 : q.toPresheafFiber U t A.obj (((toSheafify J P).app (op U)).hom a0) =
      ((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P)).hom
        ((q.toPresheafFiber U t P).hom a0) := e1
  rw [h0]
  have hinv : (asIso ((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P))).inv.hom
      (((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P)).hom
        ((q.toPresheafFiber U t P).hom a0)) = (q.toPresheafFiber U t P).hom a0 :=
    DFunLike.congr_fun (congrArg (fun ψ => ψ.hom)
      (asIso ((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P))).hom_inv_id) _
  rw [hinv]
  have hePQ : ((q.presheafFiber (A := RingCat.{u + 1})).map ePQ.hom).hom
      ((q.toPresheafFiber U t P).hom a0) =
      (q.toPresheafFiber U t (Q ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).hom a0 :=
    DFunLike.congr_fun (congrArg (fun ψ => ψ.hom)
      (q.toPresheafFiber_naturality ePQ.hom U t)) a0
  rw [hePQ]
  change (homC.hom ((Stacks.commRingPresheafFiberIso q Q).hom.hom
    ((q.toPresheafFiber U t (Q ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).hom a0))).down = _
  rw [e2, e3]
  rfl

/-- Germ representative: a germ of a sheafified section at a lifted Zariski point is
represented, on a smaller neighborhood, by a presheaf section. -/
@[blueprint "etale_zariski_geometric_stalk_rings_germ_representative"]
theorem geometricStalkGermRepresentative (X : Scheme.{u})
    (q : GrothendieckTopology.Point.{u + 1}
      ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
        (Opens.grothendieckTopology X))) :
    let E : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let J := E.inverse.inducedTopology (Opens.grothendieckTopology X)
    let P : (AsSmall.{u + 1} X.Opens)ᵒᵖ ⥤ RingCat.{u + 1} :=
      E.inverse.op ⋙ X.ringCatSheaf.obj ⋙
        ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
           map := fun f => RingCat.ofHom
             (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
           map_id := by intro R; ext a; rfl
           map_comp := by intro R S T f g; ext a; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})
    let A := zariskiLiftedStructureSheaf.{u, u + 1} X
    ∀ (U : AsSmall.{u + 1} X.Opens) (t : q.fiber.obj U) (a : A.obj.obj (op U)),
      ∃ (V : AsSmall.{u + 1} X.Opens) (tV : q.fiber.obj V) (f : V ⟶ U),
        q.fiber.map f tV = t ∧
        ∃ a0 : ↥(P.obj (op V)),
          q.toPresheafFiber V tV A.obj (((toSheafify J P).app (op V)).hom a0) =
            q.toPresheafFiber V tV A.obj (A.obj.map f.op a) := by
  intro E J P A U t a
  haveI : IsIso ((q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P)) := inferInstance
  let α := (q.presheafFiber (A := RingCat.{u + 1})).map (toSheafify J P)
  let m0 : ↥((q.presheafFiber (A := RingCat.{u + 1})).obj P) :=
    (asIso α).inv.hom ((q.toPresheafFiber U t A.obj).hom a)
  obtain ⟨V, tV, f, hf, z, hz⟩ :=
    Stacks.exists_toPresheafFiber_family q P U t (l := 1) (fun _ => m0)
  refine ⟨V, tV, f, hf, z 0, ?_⟩
  have hnat := DFunLike.congr_fun (congrArg (fun ψ => ψ.hom)
    (q.toPresheafFiber_naturality (toSheafify J P) V tV)) (z 0)
  have h1 : α.hom ((q.toPresheafFiber V tV P).hom (z 0)) =
      (q.toPresheafFiber U t A.obj).hom a := by
    rw [hz 0]
    exact DFunLike.congr_fun (congrArg (fun ψ => ψ.hom) (asIso α).inv_hom_id) _
  have hw := DFunLike.congr_fun (congrArg (fun ψ => ψ.hom)
    (q.toPresheafFiber_w f tV A.obj)) a
  rw [hf] at hw
  exact hnat.symm.trans (h1.trans hw.symm)

end HodgeAtoms.SchemeEtaleZariski
