module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u
/-- Reading a module map into a direct image on underlying sheaves of sets, through any function
of the value. -/
private theorem directImage_underlying_eval {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [K.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{u+1} (ringCatSheaf R)) (M : SheafOfModules.{u+1} (ringCatSheaf S))
    (t : N ⟶ (moduleDirectImage φ).obj M) {W : C} (m : N.val.obj (op W)) {Z : Type*}
    (ev : ((moduleDirectImage φ).obj M).val.obj (op W) → Z) :
    ev (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})).map t ≫
        (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app M).hom.app (op W) m) = ev (t.val.app (op W) m) :=
  congrArg ev (directImage_underlying_app φ N M t m)

set_option cleanup.letToHave false in
/-- A module map into an étale direct image, read on underlying sheaves of sets at a section
pair, is the étale evaluation. -/
private theorem etaleEvalPub_eq_underlying
    {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {N : DifferentialStackModules X} {M : DifferentialStackModules Y}
    (t : N ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).obj M)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : ((sectionPairFunctor f hX hY).obj V).obj.obj (op W))
    (y : N.val.obj (op V)) :
    (((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map t ≫
        (eqToIso (moduleDirectImage_comp_underlying (inducedEtaleRingedToposMorphism f hX hY))).hom.app M).hom.app (op V) y).hom.app (op W) p = etaleEvalPub f hX hY t V W p y := by
  refine Eq.trans ?_ (etaleEvalPub_apply f hX hY t V W p y).symm
  exact directImage_underlying_eval (inducedEtaleRingedToposMorphism f hX hY) N M t y (fun z : (sectionPairFunctor f hX hY).obj V ⟶ (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙ sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M => z.hom.app (op W) p)

set_option cleanup.letToHave false in
/-- Evaluation on underlying sheaves of sets respects any commuting square
into étale module direct images. -/
theorem etaleEvalOnTypes_map {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {M N : DifferentialStackModules X} {P Q : DifferentialStackModules Y}
    (v : M ⟶ N) (w : P ⟶ Q)
    (a : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).obj P)
    (b : N ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).obj Q)
    (h : v ≫ b = a ≫ (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).map w)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : ((sectionPairFunctor f hX hY).obj V).obj.obj (op W))
    (x : M.val.obj (op V)) :
    let G := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})
    let e := eqToIso (moduleDirectImage_comp_underlying (inducedEtaleRingedToposMorphism f hX hY))
    ((G.map b ≫ e.hom.app Q).hom.app (op V) (v.val.app (op V) x)).hom.app (op W) p =
      w.val.app (op W) (((G.map a ≫ e.hom.app P).hom.app (op V) x).hom.app (op W) p) := by
  exact (etaleEvalPub_eq_underlying f hX hY b V W p _).trans
    ((etaleEvalPub_naturality_pub f hX hY v w a b h V W p x).trans
      (congrArg (w.val.app (op W)) (etaleEvalPub_eq_underlying f hX hY a V W p x).symm))

/-- Naturality in the module of the underlying adjunction unit between the
underlying sheaves of types, for an arbitrary morphism of ringed topoi. -/
theorem modulePullbackUnitOnTypes_naturality_mor
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : RingedToposMorphism R S)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf R)} (v : M ⟶ N) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map v ≫
      modulePullbackUnitOnTypes φ N =
    modulePullbackUnitOnTypes φ M ≫
      φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).map
          ((modulePullback R S φ).map v)) := by
  have hnat : v ≫ (modulePullbackDirectImageAdjunction R S φ).unit.app N =
      (modulePullbackDirectImageAdjunction R S φ).unit.app M ≫
        (moduleDirectImage φ).map ((modulePullback R S φ).map v) :=
    (modulePullbackDirectImageAdjunction R S φ).unit.naturality v
  calc
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map v ≫
      modulePullbackUnitOnTypes φ N
        = (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map v ≫
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map
              ((modulePullbackDirectImageAdjunction R S φ).unit.app N) ≫
            (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app
              ((modulePullback R S φ).obj N)) := by
            rw [modulePullbackUnitOnTypes_apply φ N]
    _ = (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).map
            (v ≫ (modulePullbackDirectImageAdjunction R S φ).unit.app N) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app
            ((modulePullback R S φ).obj N) := by
            rw [← Category.assoc, ← Functor.map_comp]
    _ = (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).map
            ((modulePullbackDirectImageAdjunction R S φ).unit.app M ≫
              (moduleDirectImage φ).map ((modulePullback R S φ).map v)) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app
            ((modulePullback R S φ).obj N) := by
            rw [hnat]
    _ = ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map
              ((modulePullbackDirectImageAdjunction R S φ).unit.app M) ≫
          (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map
              ((moduleDirectImage φ).map ((modulePullback R S φ).map v))) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app
            ((modulePullback R S φ).obj N) := by
            rw [Functor.map_comp]
    _ = (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map
              ((modulePullbackDirectImageAdjunction R S φ).unit.app M) ≫
          ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map
              ((moduleDirectImage φ).map ((modulePullback R S φ).map v)) ≫
            (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app
              ((modulePullback R S φ).obj N)) := by
            rw [Category.assoc]
    _ = (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map
              ((modulePullbackDirectImageAdjunction R S φ).unit.app M) ≫
          ((eqToIso (moduleDirectImage_comp_underlying φ)).hom.app
              ((modulePullback R S φ).obj M) ≫
            φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{u + 1})).map
                ((modulePullback R S φ).map v))) := by
            have hnat_e := (eqToIso (moduleDirectImage_comp_underlying φ)).hom.naturality
              ((modulePullback R S φ).map v)
            simp only [Functor.comp_map] at hnat_e ⊢
            rw [hnat_e]
    _ = ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
            sheafCompose J (forget AddCommGrpCat.{u + 1})).map
              ((modulePullbackDirectImageAdjunction R S φ).unit.app M) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app
            ((modulePullback R S φ).obj M)) ≫
          φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).map
              ((modulePullback R S φ).map v)) := by
            rw [Category.assoc]
    _ = modulePullbackUnitOnTypes φ M ≫
          φ.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
            sheafCompose K (forget AddCommGrpCat.{u + 1})).map
              ((modulePullback R S φ).map v)) := by
            rw [← modulePullbackUnitOnTypes_apply φ M]

set_option backward.isDefEq.respectTransparency false in
/-- The underlying adjunction unit evaluated at a section pair is natural in the module. -/
theorem etalePullbackUnitOnTypes_map {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {M N : DifferentialStackModules X} (v : M ⟶ N)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : ((sectionPairFunctor f hX hY).obj V).obj.obj (op W))
    (x : M.val.obj (op V)) :
    ((((modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) N)).hom.app (op V) (v.val.app (op V) x)).hom.app (op W) p) =
      ((modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism f hX hY)).map v).val.app (op W) (((((modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M)).hom.app (op V) x).hom.app (op W) p)) := by
  have hmor :
      (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map v ≫
        modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) N =
      modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M ≫
        ((inducedEtaleRingedToposMorphism f hX hY).geometric.R).map
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map
            ((modulePullback (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism f hX hY)).map v)) :=
    modulePullbackUnitOnTypes_naturality_mor
      (R := structureSheafCommRing X.toSchPseudofunctor)
      (S := structureSheafCommRing Y.toSchPseudofunctor)
      (J := etaleTopology X.toSchPseudofunctor)
      (K := etaleTopology Y.toSchPseudofunctor)
      (φ := inducedEtaleRingedToposMorphism f hX hY) v
  have h' :
      (modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) N).hom.app (op V)
          (v.val.app (op V) x) =
        (((inducedEtaleRingedToposMorphism f hX hY).geometric.R).map
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map
            ((modulePullback (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism f hX hY)).map v))).hom.app (op V)
          ((modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M).hom.app (op V) x) := by
    have h := congrArg (fun ψ => ψ.hom.app (op V) x) hmor
    have h1 : (((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map v) ≫
        modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) N).hom.app (op V) x =
      (modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) N).hom.app (op V)
        ((((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map v).hom.app (op V)) x) := rfl
    have h2 : (((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map v).hom.app (op V)) x =
      (v.val.app (op V)) x := rfl
    have h3 : (modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M ≫
        ((inducedEtaleRingedToposMorphism f hX hY).geometric.R).map
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map
            ((modulePullback (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism f hX hY)).map v))).hom.app (op V) x =
      ((((inducedEtaleRingedToposMorphism f hX hY).geometric.R).map
          ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
            sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map
            ((modulePullback (structureSheafCommRing X.toSchPseudofunctor)
              (structureSheafCommRing Y.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism f hX hY)).map v))).hom.app (op V))
        ((modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M).hom.app (op V) x) := rfl
    rw [h1, h2, h3] at h
    exact h
  have hmap := etaleDirectImage_map_app_hom f hX hY ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙ sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map ((modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism f hX hY)).map v))
    V ((modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M).hom.app (op V) x) W p
  have hconv : ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙ sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u+1})).map ((modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism f hX hY)).map v)).hom.app (op W)
        (((modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M).hom.app (op V) x).hom.app (op W) p) =
      ((modulePullback (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism f hX hY)).map v).val.app (op W)
        (((modulePullbackUnitOnTypes (inducedEtaleRingedToposMorphism f hX hY) M).hom.app (op V) x).hom.app (op W) p) := rfl
  exact (congrArg (fun z => z.hom.app (op W) p) h').trans (hmap.trans hconv)

end HodgeAtoms.Stack
