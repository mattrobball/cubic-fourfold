module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

section
variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {T : Sheaf H CommRingCat.{u + 1}}

/-- Agreement on point values implies agreement of adjoint sections. -/
theorem pullbackMate_eq_section (f : RingedToposMorphism R S)
    (I : SheafOfModules.{u+1} (ringCatSheaf R)) (M : SheafOfModules.{u+1} (ringCatSheaf S))
    (a b : (modulePullback R S f).obj I ⟶ M) (V : C) (z : I.val.obj (op V))
    (h : ∀ (W : D) (s : (f.geometric.L.obj
        ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W)),
      (a.val.app (op W)).hom (modulePullbackPointValue f I s z) =
        (b.val.app (op W)).hom (modulePullbackPointValue f I s z)) :
    let A := (modulePullbackDirectImageAdjunction R S f).homEquiv I M
    ((A a).val.app (op V)).hom z = ((A b).val.app (op V)).hom z :=
  evaluateDirectImageSection_ext f.geometric (V := V)
    (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{u+1})).obj M)
    (x := (((modulePullbackDirectImageAdjunction R S f).homEquiv I M a).val.app (op V)).hom z)
    (y := (((modulePullbackDirectImageAdjunction R S f).homEquiv I M b).val.app (op V)).hom z)
    fun W s => (evaluateDirectImageSection_homEquiv f I M a s z).trans
      ((h W s).trans (evaluateDirectImageSection_homEquiv f I M b s z).symm)


/-- Point values after pullback preserve a generating family of sections. -/
theorem pullback_ext_of_sections (f : RingedToposMorphism R S)
    (I : SheafOfModules.{u+1} (ringCatSheaf R)) (ι : Type*) (X : ι → Type*)
    (O : ι → C) (z : ∀ i, X i → I.val.obj (op (O i)))
    (ht : ∀ (E : SheafOfModules.{u+1} (ringCatSheaf R)) (a b : I ⟶ E),
      (∀ i x, (a.val.app (op (O i))).hom (z i x) = (b.val.app (op (O i))).hom (z i x)) → a = b)
    (Q : SheafOfModules.{u+1} (ringCatSheaf S))
    (a b : (modulePullback R S f).obj I ⟶ Q)
    (h : ∀ i (x : X i) (W : D) (s : (f.geometric.L.obj
        ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj (O i)))).obj.obj (op W)),
      (a.val.app (op W)).hom (modulePullbackPointValue f I s (z i x)) =
        (b.val.app (op W)).hom (modulePullbackPointValue f I s (z i x))) : a = b := by
  let A := (modulePullbackDirectImageAdjunction R S f).homEquiv I Q
  exact A.injective (ht ((moduleDirectImage f).obj Q) (A a) (A b) fun i x =>
    pullbackMate_eq_section f I Q a b (O i) (z i x) (h i x))

end

set_option backward.isDefEq.respectTransparency false in
/-- Equality after one pullback from the small étale site can be tested
on pulled values of the original scheme sections. -/
theorem chartZariski_pullback_ext (P : Scheme.{u}) (N : P.Modules)
    {D : Type (u+1)} [SmallCategory D]
    {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {S : Sheaf K CommRingCat.{u+1}}
    (f : RingedToposMorphism (EtaleRing P) S)
    (Q : SheafOfModules.{u+1} (ringCatSheaf S)) :
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let O := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P chart.v chart.isEtale
    let I := (normalChartEtaleModule P).obj N
    let I' := (modulePullback _ S f).obj I
    ∀ (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
          schemeEtaleZariskiModulePresheaf P I)
      (a b : I' ⟶ Q),
      (∀ (V : P.Opens) (x : N.val.obj (op V)) (W : D)
        (s : (f.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
          (yoneda.obj (O.obj V)))).obj.obj (op W)),
        let z := cast (etaleZariskiDirectImage_obj_eq_top P I V) (r.hom.app (op V) (ULift.up x))
        let y := modulePullbackPointValue f I s z
        (a.val.app (op W)).hom y = (b.val.app (op W)).hom y) → a = b := by

  intro chart O I I' r a b h
  exact pullback_ext_of_sections f I P.Opens (fun V => N.val.obj (op V)) O.obj
    (fun V x => cast (etaleZariskiDirectImage_obj_eq_top P I V) (r.hom.app (op V) (ULift.up x)))
    (fun E => chartZariski_sections_ext P N E r) Q a b h

set_option backward.isDefEq.respectTransparency false in
/-- Equality after two pullbacks from the small étale site can be tested
on twice pulled values of the original scheme sections. -/
theorem chartZariski_doublePullback_ext (P : Scheme.{u}) (N : P.Modules)
    {D B : Type (u+1)} [SmallCategory D] [SmallCategory B]
    {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify H AddCommGrpCat.{u+1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {S : Sheaf K CommRingCat.{u+1}} {T : Sheaf H CommRingCat.{u+1}}
    (f : RingedToposMorphism (EtaleRing P) S) (g : RingedToposMorphism S T)
    (Q : SheafOfModules.{u+1} (ringCatSheaf T)) :
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let O := zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P chart.v chart.isEtale
    let I := (normalChartEtaleModule P).obj N
    let I' := (modulePullback _ S f).obj I
    ∀ (r : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
          schemeEtaleZariskiModulePresheaf P I)
      (a b : (modulePullback S T g).obj I' ⟶ Q),
      (∀ (V : P.Opens) (x : N.val.obj (op V)) (W : D) (X : B)
        (s : (f.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
          (yoneda.obj (O.obj V)))).obj.obj (op W))
        (q : (g.geometric.L.obj
          ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj W))).obj.obj (op X)),
        let z := cast (etaleZariskiDirectImage_obj_eq_top P I V) (r.hom.app (op V) (ULift.up x))
        let y := modulePullbackPointValue g I' q (modulePullbackPointValue f I s z)
        (a.val.app (op X)).hom y = (b.val.app (op X)).hom y) → a = b := by
  intro chart O I I' r a b h
  let A := (modulePullbackDirectImageAdjunction S T g).homEquiv I' Q
  refine A.injective ?_
  refine chartZariski_pullback_ext P N f ((moduleDirectImage g).obj Q) r (A a) (A b) ?_
  intro V x W s z y
  exact pullbackMate_eq_section g I' Q a b W y (fun X q => h V x W X s q)

end HodgeAtoms.Stack
