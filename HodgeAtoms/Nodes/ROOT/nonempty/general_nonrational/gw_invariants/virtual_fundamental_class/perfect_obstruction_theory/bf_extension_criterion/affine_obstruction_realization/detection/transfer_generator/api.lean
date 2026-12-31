module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.point_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)

universe w u

set_option backward.isDefEq.respectTransparency false in
/-- The degree map of the transfer is adjoint to the corresponding component
of the simplicial cotangent map under the two extension identifications. -/
theorem cotangentTransferComplexMap_degree
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))] (r : ℕ) :
  let F := modulePullback B B' g
  let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B B' g
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let s := cotangentSimplicialModuleOfSheafMap.{w} φ
  let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let L' := (AlgebraicTopology.alternatingFaceMapComplex _).obj t
  let u := L.extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f r)
  let v := L'.extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f r)
  (cotangentTransferComplexMap φ φ' g a comm).f (-(r : ℤ)) =
    F.map u.hom ≫ (adj.homEquiv (s.obj (op ⦋r⦌)) (t.obj (op ⦋r⦌))).symm (k.app (op ⦋r⦌)) ≫
      v.inv := by
  intro F adj k s t L L' eExt eExt'
  let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let m := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l
  let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
    (ComplexShape.embeddingDownNat.extendFunctor _).map m
  change n.f (-(r : ℤ)) = _
  dsimp only [n, m, HomologicalComplex.comp_f]
  rw [HomologicalComplex.mapExtendCanonicalIso_hom_f F L ComplexShape.embeddingDownNat
    (ComplexShape.embeddingDownNat_f r)]
  have hext_map : ((ComplexShape.embeddingDownNat.extendFunctor
      (SheafOfModules.{w} (ringCatSheaf B'))).map
      ((E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l)).f (-(r : ℤ)) =
      (((F.mapHomologicalComplex _).obj L).extendXIso ComplexShape.embeddingDownNat
        (ComplexShape.embeddingDownNat_f r)).hom ≫
      (l.app (op ⦋r⦌)) ≫ eExt'.inv := by
    change (HomologicalComplex.extendMap _ ComplexShape.embeddingDownNat).f (-(r : ℤ)) = _
    rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat
      (ComplexShape.embeddingDownNat_f r)]
    simp only [HomologicalComplex.comp_f]
    rfl
  rw [hext_map, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

local notation "cc" => ComplexShape.up ℤ

set_option backward.isDefEq.respectTransparency false in
/-- In the coordinates given by the identity comparison, cochain transfer
acts on each differential by the corresponding polynomial map. -/
theorem affineObstruction_transfer_generator
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B D : Sheaf J CommRingCat.{u+1}} (f : A ⟶ B) (r : D ⟶ B)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    (G : RingedToposMorphism B B) (e : RingedToposMorphism.Iso G (RingedToposMorphism.id B))
    (a : (ringedInverseImage G.geometric).obj A ⟶ D)
    (ha : (ringedInverseImage G.geometric).map f ≫ G.structureMap = a ≫ r)
    (n : ℕ) (V : C)
    (x : ((presheafCotangentAugmentedStages f.hom).obj (op ⦋n⦌)).left.right.obj (op V)) :
    let _ : (modulePullback B B G).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B B G).choose
    let _ : (modulePullback B B (RingedToposMorphism.id B)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose
    let K := cotangentCochainComplexOfSheafMap f
    let i := (NatIso.mapHomologicalComplex (modulePullbackTwoIso e) cc).app K ≪≫
      (NatIso.mapHomologicalComplex (modulePullbackIdIso B) cc).app K ≪≫
      (Functor.mapHomologicalComplexIdIso _ cc).app K
    let d := i.inv ≫ cotangentTransferComplexMap f r G a ha
    let j := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap f)).extendXIso ComplexShape.embeddingDownNat
        (ComplexShape.embeddingDownNat_f n)
    let j' := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap r)).extendXIso ComplexShape.embeddingDownNat
        (ComplexShape.embeddingDownNat_f n)
    let pt := (e.toGeometricIso.alpha.inv.app
      ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).hom.app (op V)
        (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V))
    (j.inv ≫ d.f (-(n : ℤ)) ≫ j'.hom).val.app (op V) (cotangentSheafGenerator f n V x) =
      cotangentSheafGenerator r n V
        ((PresheafPolynomial.stageEquiv r.hom (op V) (n + 1)).symm
          (TauCeti.PolynomialResolution.map
            (cotangentPulledBackRingSections G.geometric a pt)
            (cotangentPulledBackRingSections G.geometric G.structureMap pt) (n + 1)
            (PresheafPolynomial.stageEquiv f.hom (op V) (n + 1) x))) := by
  intro addG addId K i d j j' pt
  let F := modulePullback B B G
  let adj := modulePullbackDirectImageAdjunction B B G
  let M := (cotangentSimplicialModuleOfSheafMap f).obj (op ⦋n⦌)
  let N := (cotangentSimplicialModuleOfSheafMap r).obj (op ⦋n⦌)
  let k := (ringedToposCotangentSimplicialMap_exists f r G a ha).choose
  let l := (adj.homEquiv M N).symm (k.app (op ⦋n⦌))
  let t : 𝟭 _ ⟶ F := (modulePullbackIdIso B).inv ≫ (modulePullbackTwoIso e).inv
  have hdeg : (cotangentTransferComplexMap f r G a ha).f (-(n : ℤ)) =
      F.map j.hom ≫ l ≫ j'.inv := cotangentTransferComplexMap_degree f r G a ha n
  have hi : i.inv.f (-(n : ℤ)) = t.app (K.X (-(n : ℤ))) := by
    change (𝟙 (K.X (-(n : ℤ))) ≫ (modulePullbackIdIso B).inv.app (K.X (-(n : ℤ)))) ≫
      (modulePullbackTwoIso e).inv.app (K.X (-(n : ℤ))) = _
    rw [Category.id_comp]
    rfl
  have hmap : j.inv ≫ d.f (-(n : ℤ)) ≫ j'.hom = t.app M ≫ l := by
    dsimp only [d, HomologicalComplex.comp_f]
    rw [hdeg, hi, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← Category.assoc (t.app _)]
    have hn : t.app (K.X (-(n : ℤ))) ≫ F.map j.hom = j.hom ≫ t.app M :=
      (t.naturality j.hom).symm
    rw [hn]
    change j.inv ≫ (j.hom ≫ t.app M) ≫ l = _
    rw [Category.assoc j.hom, Iso.inv_hom_id_assoc]
  let m := cotangentSheafGenerator f n V x
  have ht : (t.app M).val.app (op V) m = modulePullbackPointValue G M pt m := by
    let Y := (presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)
    let z := ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
    have hp : (e.toGeometricIso.alpha.hom.app Y).hom.app (op V) pt = z :=
      congrArg (fun s => s.hom.app (op V) z) (e.toGeometricIso.alpha.inv_hom_id_app Y)
    have h := modulePullbackPointValue_twoIso_inv e M pt m
    rw [hp, ← modulePullbackIdIso_inv_point B M V m] at h
    exact h
  rw [hmap]
  change l.val.app (op V) ((t.app M).val.app (op V) m) = _
  rw [ht]
  have hl : adj.homEquiv M N l = k.app (op ⦋n⦌) := Equiv.apply_symm_apply _ _
  have hv := evaluateDirectImageSection_homEquiv G M N l pt m
  change evaluateDirectImageSection G.geometric pt
    (((adj.homEquiv M N l).val.app (op V)).hom m) = _ at hv
  rw [hl] at hv
  exact hv.symm.trans ((ringedToposCotangentSimplicialMap_exists f r G a ha).choose_spec.1
    n V V pt x)

end HodgeAtoms.Stack
