module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.Algebra.Category.Ring.Colimits
public import TauCeti.RingTheory.StrictHenselization.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.«etale_zariski_geometric_stalk_rings.decomp»

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- At a geometric point, the change of topology induces the strict henselization
map on stalk rings, up to compatible identifications. -/
@[blueprint "etale_zariski_geometric_stalk_rings"]
theorem etaleZariski_geometric_stalk_rings (X : Scheme.{u})
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (schemeStack X).toSchPseudofunctor))
    (y : HodgeAtoms.Stack.GeometricPoint (schemeStack X))
    (hy : p.fiber ≅ geometricPointEtaleFiber y.point) :
    let E : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let F := E.inverse ⋙ zariskiRestrictionSiteFunctor
      (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    let A := zariskiLiftedStructureSheaf.{u, u + 1} X
    let B := structureSheaf (schemeStack X).toSchPseudofunctor
    ∃ (x : X) (q : GrothendieckTopology.Point.{u + 1}
        (E.inverse.inducedTopology (Opens.grothendieckTopology X)))
      (e : q.fiber ≅ F ⋙ p.fiber)
      (i : (q.presheafFiber (A := RingCat.{u + 1})).obj A.obj ≃+* X.presheaf.stalk x)
      (j : (p.presheafFiber (A := RingCat.{u + 1})).obj B.obj ≃+*
        TauCeti.StrictHenselization.algebra (X.presheaf.stalk x)
          (SeparableClosure (IsLocalRing.ResidueField (X.presheaf.stalk x)))),
      ∀ (U : AsSmall.{u + 1} X.Opens) (t : q.fiber.obj U) (a : A.obj.obj (op U)),
        algebraMap (X.presheaf.stalk x) _ (i (q.toPresheafFiber U t A.obj a)) =
          j (p.toPresheafFiber (F.obj U) (e.hom.app U t) B.obj
            ((etaleZariskiRingMap X).hom.app (op U) a)) := by
  dsimp only
  let E : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
  let F := E.inverse ⋙ G
  let J := E.inverse.inducedTopology (Opens.grothendieckTopology X)
  let A := zariskiLiftedStructureSheaf.{u, u + 1} X
  let B := structureSheaf (schemeStack X).toSchPseudofunctor
  let P : (AsSmall.{u + 1} X.Opens)ᵒᵖ ⥤ RingCat.{u + 1} :=
    E.inverse.op ⋙ X.ringCatSheaf.obj ⋙
      ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
         map := fun f => RingCat.ofHom
           (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
         map_id := by intro R; ext s; rfl
         map_comp := by intro R S T f g; ext s; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})
  obtain ⟨x, q, e, hx, hqNonempty, -, hqSub⟩ := geometricStalkZariskiPoint X p y hy
  obtain ⟨i, hi⟩ := geometricStalkZariskiStalkRing X x q hqNonempty hqSub
  obtain ⟨j, hj⟩ := geometricStalkEtaleStalkRing X p y hy x hx
  refine ⟨x, q, e, i, j, ?_⟩
  let φstalk : (q.presheafFiber (A := RingCat.{u + 1})).obj A.obj ⟶
      (p.presheafFiber (A := RingCat.{u + 1})).obj B.obj :=
    q.presheafFiberDesc
      (fun W tW => (etaleZariskiRingMap X).hom.app (op W) ≫
        p.toPresheafFiber (F.obj W) (e.hom.app W tW) B.obj)
      (fun W₁ W₂ g tW₁ => by
        have hnat := ((etaleZariskiRingMap X).hom.naturality g.op)
        have he : e.hom.app W₂ (q.fiber.map g tW₁) = p.fiber.map (F.map g) (e.hom.app W₁ tW₁) :=
          ConcreteCategory.congr_hom (e.hom.naturality g) tW₁
        rw [he, ← p.toPresheafFiber_w (F.map g) (e.hom.app W₁ tW₁) B.obj]
        first
          | exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ p.toPresheafFiber (F.obj W₁) (e.hom.app W₁ tW₁) B.obj) hnat).trans
                (Category.assoc _ _ _))
          | (simp only [← Category.assoc, hnat]))
  have hφstalk : ∀ (W : AsSmall.{u + 1} X.Opens) (tW : q.fiber.obj W) (s : A.obj.obj (op W)),
      φstalk.hom ((q.toPresheafFiber W tW A.obj).hom s) =
        (p.toPresheafFiber (F.obj W) (e.hom.app W tW) B.obj).hom
          (((etaleZariskiRingMap X).hom.app (op W)).hom s) := fun W tW s => by
    have h1 : q.toPresheafFiber W tW A.obj ≫ φstalk =
        (etaleZariskiRingMap X).hom.app (op W) ≫
          p.toPresheafFiber (F.obj W) (e.hom.app W tW) B.obj :=
      q.toPresheafFiber_presheafFiberDesc _ _ W tW
    exact DFunLike.congr_fun (congrArg RingCat.Hom.hom h1) s
  intro U t a
  obtain ⟨V, tV, f, hf, a0, ha0⟩ := geometricStalkGermRepresentative X q U t a
  have hgerm : q.toPresheafFiber U t A.obj a =
      q.toPresheafFiber V tV A.obj (((toSheafify J P).app (op V)).hom a0) := by
    have hw := DFunLike.congr_fun (congrArg (fun ψ => ψ.hom)
      (q.toPresheafFiber_w f tV A.obj)) a
    rw [hf] at hw
    exact hw.symm.trans ha0.symm
  rw [hgerm, hi V tV a0]
  have hrhs1 : p.toPresheafFiber (F.obj U) (e.hom.app U t) B.obj
        ((etaleZariskiRingMap X).hom.app (op U) a) =
      p.toPresheafFiber (F.obj V) (e.hom.app V tV) B.obj
        ((etaleZariskiRingMap X).hom.app (op V) (((toSheafify J P).app (op V)).hom a0)) := by
    rw [← hφstalk U t a, hgerm, hφstalk V tV (((toSheafify J P).app (op V)).hom a0)]
  rw [hrhs1, etaleZariskiRingMap_toSheafify_apply X a0]
  have heval := hj (E.inverse.obj V) ((hqNonempty V).mp ⟨tV⟩) (e.hom.app V tV)
    ((representedGlobalSectionsEvaluation (E.inverse.obj V).toScheme).symm
      ((X.restrictFunctorΓ.inv.app (op (E.inverse.obj V))).hom (ULift.ringEquiv a0)))
  refine Eq.trans ?_ heval.symm
  have hsec : (E.inverse.obj V).topIso.hom
      ((representedGlobalSectionsEvaluation (E.inverse.obj V).toScheme)
        ((representedGlobalSectionsEvaluation (E.inverse.obj V).toScheme).symm
          ((X.restrictFunctorΓ.inv.app (op (E.inverse.obj V))).hom (ULift.ringEquiv a0)))) =
      a0.down := by
    first
      | erw [RingEquiv.apply_symm_apply]
      | simp only [RingEquiv.apply_symm_apply]
    first
      | exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
          (X.restrictFunctorΓ.inv_hom_id_app (op (E.inverse.obj V)))) a0.down
      | (have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
          (X.restrictFunctorΓ.inv_hom_id_app (op (E.inverse.obj V)))) a0.down
         simpa using h)
  rw [hsec]

end HodgeAtoms.SchemeEtaleZariski
