module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism_point_germ
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.point_inverse_image_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionStructureTranspose

/-!
# The induced point of the target of a morphism of Deligne–Mumford stacks, on germs

For `g : X' ⟶ X` between Deligne–Mumford stacks, a point `p` of the small étale site of `X'`
over a geometric point `x`, and étale charts with a compatible lift of `x`, we give one point
`q` of the small étale site of `X` carrying all three identifications used for stalks along
`g`, compatible with each other on germs:
* `e_stalk : q⁻¹ ≅ g⁻¹ ⋙ p⁻¹` (stalks of inverse images);
* `ι : q.fiber ≅ u_g ⋙ p⁻¹` (the section-pair description of the fibre);
* `eq : q.fiber ≅` the geometric-point fibre of `g ∘ x`, by evaluating section pairs.
On germs of the structure sheaf, the stalk at `p` of the counit after `e_stalk` sends the germ
of the transpose of the structure map at a section pair to the germ of the pulled-back function.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The induced point on the target of a morphism of Deligne–Mumford stacks, with its stalk
identification `e_stalk`, its section-pair fibre `ι` and its geometric-point fibre `eq`,
computed on germs. -/
theorem exists_inducedEtalePoint_germ_of_charts {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    {V : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (η_f : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ebt : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :
    ∃ (q : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor))
      (e_stalk : q.sheafFiber (A := Type (u + 1)) ≅
        (inducedEtaleRingedToposMorphism g hX hX').geometric.L ⋙
          p.sheafFiber (A := Type (u + 1)))
      (ι : q.fiber ≅ sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
      (eq : q.fiber ≅ geometricPointEtaleFiber (x.point.vcomp g)),
      (∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W')),
        cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp g)))
            (eq.hom.app W (ι.inv.app W
              (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))) =
          { fst := Discrete.mk ()
            snd := ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
              ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))
            iso := (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
                ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).iso ≪≫ (W'.v.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso
                  (eqToIso (ULift.up_down ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd)).symm)) ≪≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2
                  ⟨op (Spec (CommRingCat.of x.K))⟩)).app
                (ULift.up (Discrete.mk ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point)) (e.hom.app W' z)).snd.down.as)))).symm }) ∧
      (∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
        (r : (structurePresheaf X.toSchPseudofunctor).obj (op W)),
        (p.presheafFiberCompIso (forget CommRingCat.{u + 1})).hom.app
            (structureSheafCommRing X'.toSchPseudofunctor).obj
          ((p.sheafFiber (A := Type (u + 1))).map
            ((inducedEtaleRingedToposMorphism g hX hX').geometric.adj.counit.app
              ((sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
                (structureSheafCommRing X'.toSchPseudofunctor)))
            (e_stalk.hom.app ((inducedEtaleRingedToposMorphism g hX hX').geometric.R.obj
                ((sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
                  (structureSheafCommRing X'.toSchPseudofunctor)))
              (q.toPresheafFiber W (ι.inv.app W
                  (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
                ((inducedEtaleRingedToposMorphism g hX hX').geometric.R.obj
                  ((sheafCompose (etaleTopology X'.toSchPseudofunctor)
                    (forget CommRingCat.{u + 1})).obj
                    (structureSheafCommRing X'.toSchPseudofunctor))).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                    (inducedEtaleRingedToposMorphism g hX hX').geometric).homEquiv
                    (structureSheafCommRing X.toSchPseudofunctor)
                    (structureSheafCommRing X'.toSchPseudofunctor)
                    (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom.app (op W)
                  ((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
                    (structurePresheaf X.toSchPseudofunctor)).app (op W) r))))) =
          (p.toPresheafFiber W' z (structureSheafCommRing X'.toSchPseudofunctor).obj).hom
            (((CategoryTheory.toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor)).app (op W')).hom
              (globalFunctionsMap sp.1.hom r))) ∧
      (∀ (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
        (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
        (s : F.obj.obj (op W)),
        e_stalk.hom.app F (q.toPresheafFiber W (ι.inv.app W
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) F.obj s) =
          p.toPresheafFiber W' z
            ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.obj F).obj
            ((sectionPairsToEtaleInverseImage hX hX' g W ≫
              (inducedEtaleRingedToposMorphism g hX hX').geometric.L.map
                (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
                  (Type (u + 1))).homEquiv (yoneda.obj W) F).symm
                  (yonedaEquiv.symm s))).hom.app (op W') sp)) := by
  obtain ⟨q, e_stalk, κ, hP⟩ := exists_point_counit_germ_geometricMorphism
    (inducedEtaleRingedToposMorphism g hX hX').geometric p
  obtain ⟨ι₀, hι₀, hι₀SP⟩ := exists_sheafifiedRepresentableIso_inducedEtale g hX hX'
  obtain ⟨qt, eqt, -, hqt, hEqt, -⟩ :=
    transportedPoint_sheafFiber_of_charts g hX hX' p x e a ha b hb f η_f s t htf ebt
  let ι : q.fiber ≅ sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)) :=
    κ ≪≫ Functor.isoWhiskerRight ι₀ (p.sheafFiber (A := Type (u + 1)))
  have HcastX : ∀ {F G : AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤ Type (u + 1)}
      (h : F = G) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (β : F.obj W),
      (eqToIso h).hom.app W β = cast (congrArg (fun K => K.obj W) h) β := by
    rintro _ _ rfl _ β
    rfl
  refine ⟨q, e_stalk, ι, ι ≪≫ eqToIso hqt.symm ≪≫ eqt, ?_, ?_, ?_⟩
  · intro W W' z sp
    have hy : ι.hom.app W (ι.inv.app W
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) =
        p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp :=
      ConcreteCategory.congr_hom (ι.inv_hom_id_app W) _
    have h1 : (ι ≪≫ eqToIso hqt.symm ≪≫ eqt).hom.app W (ι.inv.app W
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) =
        eqt.hom.app W (cast (congrArg (fun F => F.obj W) hqt.symm)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) := by
      exact (congrArg (fun y => eqt.hom.app W ((eqToIso hqt.symm).hom.app W y)) hy).trans
        (congrArg (fun y => eqt.hom.app W y) (HcastX hqt.symm W _))
    rw [h1]
    exact hEqt W W' z sp
  · intro W W' z sp r
    let p₀ := (ι₀.inv.app W).hom.app (op W') sp
    have hy0 : κ.hom.app W (ι.inv.app W
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) =
        p.toPresheafFiber W' z
          ((inducedEtaleGeometricMorphism g hX hX').L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj W))).obj p₀ := by
      have hk := ConcreteCategory.congr_hom (κ.inv_hom_id_app W)
        ((p.sheafFiber (A := Type (u + 1))).map (ι₀.inv.app W)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
      refine hk.trans ?_
      exact ConcreteCategory.congr_hom
        (p.toPresheafFiber_naturality (A := Type (u + 1)) (ι₀.inv.app W).hom W' z) sp
    have h2 := hP ((sheafCompose (etaleTopology X'.toSchPseudofunctor)
        (forget CommRingCat.{u + 1})).obj (structureSheafCommRing X'.toSchPseudofunctor)) W
      (ι.inv.app W (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (inducedEtaleRingedToposMorphism g hX hX').geometric).homEquiv
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom.app (op W)
        ((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op W) r))
      W' z p₀ hy0
    rw [h2]
    refine (ConcreteCategory.congr_hom (p.toPresheafFiber_presheafFiberCompIso_hom_app
      (forget CommRingCat.{u + 1}) W' z (structureSheafCommRing X'.toSchPseudofunctor).obj)
      _).trans ?_
    have hsm : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (inducedEtaleRingedToposMorphism g hX hX').geometric).homEquiv
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor))
          (inducedEtaleRingedToposMorphism g hX hX').structureMap =
        structureSheafRingMap g hX hX' :=
      inducedEtale_structureMap_homEquiv g hX hX'
    have h3 : evaluateDirectImageSection (inducedEtaleRingedToposMorphism g hX hX').geometric p₀
        (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (inducedEtaleRingedToposMorphism g hX hX').geometric).homEquiv
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom.app (op W)
        ((CategoryTheory.toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op W) r)) =
        ((CategoryTheory.toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor)).app (op W')).hom
          (globalFunctionsMap sp.1.hom r) := by
      rw [hsm]
      refine (congrArg (evaluateDirectImageSection
        (F := (sheafCompose (etaleTopology X'.toSchPseudofunctor)
          (forget CommRingCat.{u + 1})).obj (structureSheafCommRing X'.toSchPseudofunctor))
        (inducedEtaleRingedToposMorphism g hX hX').geometric p₀)
        (structureSheafRingMap_toSheafify_app g hX hX' W r)).trans ?_
      exact (hι₀ W (sectionwiseValue g hX hX' W r) W' sp).trans
        (sectionwiseValue_hom_app_apply g hX hX' W r (op W') sp)
    rw [h3]
    rfl
  · intro F W W' z sp s
    let p₀ := (ι₀.inv.app W).hom.app (op W') sp
    have hy0 : κ.hom.app W (ι.inv.app W
        (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)) =
        p.toPresheafFiber W' z
          ((inducedEtaleGeometricMorphism g hX hX').L.obj
            ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj W))).obj p₀ := by
      have hk := ConcreteCategory.congr_hom (κ.inv_hom_id_app W)
        ((p.sheafFiber (A := Type (u + 1))).map (ι₀.inv.app W)
          (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp))
      refine hk.trans ?_
      exact ConcreteCategory.congr_hom
        (p.toPresheafFiber_naturality (A := Type (u + 1)) (ι₀.inv.app W).hom W' z) sp
    have hSP : ι₀.inv.app W = sectionPairsToEtaleInverseImage hX hX' g W :=
      (hι₀SP W).trans (sectionPairsToEtaleInverseImage_eq hX hX' g W).symm
    refine (toPresheafFiber_inverseImage_of_counit_germ
      (inducedEtaleRingedToposMorphism g hX hX').geometric p q e_stalk κ hP F W _ s W' z p₀
      hy0).trans ?_
    simp only [p₀, hSP]
    rfl

end HodgeAtoms.Stack
