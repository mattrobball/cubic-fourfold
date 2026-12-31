module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.section_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.terminal_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- The coefficient map for the identity square of a square-zero thickening followed by
pullback evaluation at a terminal étale point fixes every section of the conormal ideal. -/
theorem affineObstruction_terminal_map_self
    {U V : Scheme.{u}} {i : U ⟶ V} (hi : IsSquareZeroThickening i)
    (w0 : 𝟙 U ≫ i = i ≫ 𝟙 V)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(V))))).obj.obj (op (I(U))))
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (hei : ∀ x, ((cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose).val.app
        (op (I(U))) (ei x) =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct V) (𝟙 _) pi
        (schemeEtaleRingEquiv V (𝟙 V) x.1))
    (p : ((Morph (𝟙 U)).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U))))).obj.obj (op (I(U)))) :
    ∀ s : (comparisonIdeal i).val.obj (op (I(U))),
      (squareZeroEtaleCoefficientMap hi hi w0).val.app (op (I(U)))
        (modulePullbackPointValue (Morph (𝟙 U)) (comparisonIdeal i) p s) = s := by
  intro s
  obtain ⟨z, hz⟩ := ei.surjective s
  rw [← hz]
  have hval := squareZero_coefficient_terminal_value
    (T := U) (T' := V) (U := U) (U' := V)
    (i := i) (a := 𝟙 U) (b := 𝟙 V) (j := i)
    hi hi w0 p pi pi z.1 (ei z) (hei z)
  dsimp only at hval
  simp only [Scheme.Hom.id_appTop] at hval
  exact terminal_kernel_section_injective hi _ _ (hval.trans (hei z).symm)

/-- Compatibility of the coefficient map with the module pullback naturality of a
section pulled back to a terminal étale point. -/
theorem affineObstruction_terminal_map_coeff_natural
    {U V W : Scheme.{u}} {i : U ⟶ V} {j : U ⟶ W}
    (hi : IsSquareZeroThickening i)
    (w0 : 𝟙 U ≫ i = i ≫ 𝟙 V)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (g : comparisonIdeal j ⟶ comparisonIdeal i)
    (p : ((Morph (𝟙 U)).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U))))).obj.obj (op (I(U))))
    (s : (comparisonIdeal j).val.obj (op (I(U)))) :
    (squareZeroEtaleCoefficientMap hi hi w0).val.app (op (I(U)))
      (modulePullbackPointValue (Morph (𝟙 U)) (comparisonIdeal i) p
        (g.val.app (op (I(U))) s)) =
    (squareZeroEtaleCoefficientMap hi hi w0).val.app (op (I(U)))
      ((((modulePullback _ _ (Morph (𝟙 U))).map g).val.app (op (I(U)))).hom
        (modulePullbackPointValue (Morph (𝟙 U)) (comparisonIdeal j) p s)) := by
  exact congrArg (fun z =>
    (squareZeroEtaleCoefficientMap hi hi w0).val.app (op (I(U))) z)
    (modulePullbackPointValue_naturality (Morph (𝟙 U)) g p s).symm

/-- Evaluation of the coefficient equation for the identity square of a thickening. -/
theorem affineObstruction_terminal_map_coeff_eval
    {U V W : Scheme.{u}} {i : U ⟶ V} {j : U ⟶ W}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (b : V ⟶ W) (w : 𝟙 U ≫ j = i ≫ b) (w0 : 𝟙 U ≫ i = i ≫ 𝟙 V)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (g : comparisonIdeal j ⟶ comparisonIdeal i)
    (hg : (modulePullback _ _ (Morph (𝟙 U))).map g ≫
        squareZeroEtaleCoefficientMap hi hi w0 =
      squareZeroEtaleCoefficientMap hj hi w)
    (p : ((Morph (𝟙 U)).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U))))).obj.obj (op (I(U))))
    (s : (comparisonIdeal j).val.obj (op (I(U)))) :
    (squareZeroEtaleCoefficientMap hi hi w0).val.app (op (I(U)))
      ((((modulePullback _ _ (Morph (𝟙 U))).map g).val.app (op (I(U)))).hom
        (modulePullbackPointValue (Morph (𝟙 U)) (comparisonIdeal j) p s)) =
    (squareZeroEtaleCoefficientMap hj hi w).val.app (op (I(U)))
      (modulePullbackPointValue (Morph (𝟙 U)) (comparisonIdeal j) p s) := by
  let a := modulePullbackPointValue (Morph (𝟙 U)) (comparisonIdeal j) p s
  have h := congrArg (fun k => (k.val.app (op (I(U)))).hom a) hg
  simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply] using h

/-- The coefficient compatibility of a map between conormal ideals identifies the map
on a section with the coefficient map applied to the pulled-back section at a terminal
étale point. -/
theorem affineObstruction_terminal_map_coeff
    {U V W : Scheme.{u}} {i : U ⟶ V} {j : U ⟶ W}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (b : V ⟶ W) (w : 𝟙 U ≫ j = i ≫ b) (w0 : 𝟙 U ≫ i = i ≫ 𝟙 V)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (g : comparisonIdeal j ⟶ comparisonIdeal i)
    (hg : (modulePullback _ _ (Morph (𝟙 U))).map g ≫
        squareZeroEtaleCoefficientMap hi hi w0 =
      squareZeroEtaleCoefficientMap hj hi w)
    (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(V))))).obj.obj (op (I(U))))
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (hei : ∀ x, ((cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose).val.app
        (op (I(U))) (ei x) =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct V) (𝟙 _) pi
        (schemeEtaleRingEquiv V (𝟙 V) x.1))
    (p : ((Morph (𝟙 U)).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(U))))).obj.obj (op (I(U))))
    (s : (comparisonIdeal j).val.obj (op (I(U)))) :
    g.val.app (op (I(U))) s =
      (squareZeroEtaleCoefficientMap hj hi w).val.app (op (I(U)))
        (modulePullbackPointValue (Morph (𝟙 U)) (comparisonIdeal j) p s) := by
  have hself := affineObstruction_terminal_map_self
    (U := U) (V := V) (i := i) hi w0 pi ei hei p (g.val.app (op (I(U))) s)
  have hnat := affineObstruction_terminal_map_coeff_natural hi w0 g p s
  have heval := affineObstruction_terminal_map_coeff_eval hi hj b w w0 g hg p s
  exact (hself.symm).trans (hnat.trans heval)

/-- For two square-zero thickenings of an affine scheme with a map between their targets,
a map of quotient-ring conormal ideals compatible with the coefficient maps sends the
kernel-section identification for the second thickening to the pushforward of the
kernel-section identification for the first. -/
theorem affineObstruction_terminal_map
    {U V W : Scheme.{u}} [IsAffine U] {i : U ⟶ V} {j : U ⟶ W}
    (hi : IsSquareZeroThickening i) (hj : IsSquareZeroThickening j)
    (b : V ⟶ W) (w : 𝟙 U ≫ j = i ≫ b) (w0 : 𝟙 U ≫ i = i ≫ 𝟙 V)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (g : comparisonIdeal j ⟶ comparisonIdeal i)
    (hg : (modulePullback _ _ (Morph (𝟙 U))).map g ≫
        squareZeroEtaleCoefficientMap hi hi w0 =
      squareZeroEtaleCoefficientMap hj hi w)
    (pi : ((Morph i).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(V))))).obj.obj (op (I(U))))
    (pj : ((Morph j).geometric.L.obj
      ((presheafToSheaf _ (Type (u + 1))).obj (yoneda.obj (I(W))))).obj.obj (op (I(U))))
    (ei : RingHom.ker i.appTop.hom ≃ (comparisonIdeal i).val.obj (op (I(U))))
    (ej : RingHom.ker j.appTop.hom ≃ (comparisonIdeal j).val.obj (op (I(U))))
    (hei : ∀ x, ((cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose).val.app
        (op (I(U))) (ei x) =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct V) (𝟙 _) pi
        (schemeEtaleRingEquiv V (𝟙 V) x.1))
    (hej : ∀ x, ((cotangentSquareZeroKernel_existsUnique (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).exists.choose).val.app
        (op (I(U))) (ej x) =
      cotangentPulledBackRingSections (Morph j).geometric (A := Struct W) (𝟙 _) pj
        (schemeEtaleRingEquiv W (𝟙 W) x.1)) :
    ∀ x : RingHom.ker j.appTop.hom,
      g.val.app (op (I(U))) (ej x) =
        ei ⟨b.appTop x.val, appTop_ker_map w x⟩ := by
  obtain ⟨p⟩ := exists_terminalEtalePoint_of_schemeMap (𝟙 U)
  intro x
  have hcoeff := affineObstruction_terminal_map_coeff hi hj b w w0 g hg pi ei hei p (ej x)
  have hw := squareZero_coefficient_terminal_value
    (T := U) (T' := V) (U := U) (U' := W)
    (i := i) (a := 𝟙 U) (b := b) (j := j)
    hi hj w p pi pj x.val (ej x) (hej x)
  dsimp only at hw
  have hmi : ((cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose).val.app
          (op (I(U))) (g.val.app (op (I(U))) (ej x)) =
      cotangentPulledBackRingSections (Morph i).geometric (A := Struct V) (𝟙 _) pi
        (schemeEtaleRingEquiv V (𝟙 V) (b.appTop x.val)) :=
    (congrArg (fun s =>
      ((cotangentSquareZeroKernel_existsUnique (Morph i).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).exists.choose).val.app
          (op (I(U))) s) hcoeff).trans hw
  exact terminal_kernel_section_injective hi _ _
    (hmi.trans (hei ⟨b.appTop x.val, appTop_ker_map w x⟩).symm)

end HodgeAtoms.Stack
