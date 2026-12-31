module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.common_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTransition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.common_triangle

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

private theorem nodalCommonPullback_comp {U V W : NodalSchemeChart f}
    {T : Scheme.{u}} {k_U : T ⟶ U.curve} {k_V : T ⟶ V.curve} {k_W : T ⟶ W.curve}
    (D : NodalCommonPullbackData U V T k_U k_V)
    (B : NodalCommonPullbackData V W T k_V k_W)
    (C : NodalCommonPullbackData U W T k_U k_W)
    (h : ∀ (m : D.curve ⟶ B.curve) (n : D.curve ⟶ C.curve),
      m ≫ B.toU = D.toV → m ≫ B.proj = D.proj →
      n ≫ C.toU = D.toU → n ≫ C.proj = D.proj → n ≫ C.toV = m ≫ B.toV) :
    (transitionOfCommonPullback D).hom ≫ (transitionOfCommonPullback B).hom =
      (transitionOfCommonPullback C).hom := by
  let m := B.sqU.lift D.toV D.proj D.sqV.w
  let n := C.sqU.lift D.toU D.proj D.sqU.w
  have mv : m ≫ B.toU = D.toV := B.sqU.lift_fst _ _ _
  have mp : m ≫ B.proj = D.proj := B.sqU.lift_snd _ _ _
  have nu : n ≫ C.toU = D.toU := C.sqU.lift_fst _ _ _
  have np : n ≫ C.proj = D.proj := C.sqU.lift_snd _ _ _
  have sm : D.sect ≫ m = 𝟙 T ≫ B.sect := by
    rw [Category.id_comp]
    apply B.sqU.hom_ext
    · rw [Category.assoc, mv, D.sect_toV, B.sect_toU]
    · rw [Category.assoc, mp, D.sect_proj, B.sect_proj]
  have sn : D.sect ≫ n = 𝟙 T ≫ C.sect := by
    rw [Category.id_comp]
    apply C.sqU.hom_ext
    · rw [Category.assoc, nu, D.sect_toU, C.sect_toU]
    · rw [Category.assoc, np, D.sect_proj, C.sect_proj]
  have sqm : IsPullback m D.proj B.proj (𝟙 T) :=
    IsPullback.of_right (by rw [mv, Category.id_comp]; exact D.sqV)
      (by rw [mp, Category.comp_id]) B.sqU
  have sqn : IsPullback n D.proj C.proj (𝟙 T) :=
    IsPullback.of_right (by rw [nu, Category.id_comp]; exact D.sqU)
      (by rw [np, Category.comp_id]) C.sqU
  have nw : n ≫ C.toV = m ≫ B.toV := by
    apply h m n mv mp nu np
  have sqw := sqm.paste_horiz B.sqV
  rw [Category.id_comp] at sqw
  have sw : D.sect ≫ m ≫ B.toV = k_W := by
    rw [← Category.assoc, sm, Category.id_comp, B.sect_toV]
  let B' : NodalCommonPullbackData V W T k_V k_W :=
    ⟨D.curve, D.proj, D.toV, m ≫ B.toV, D.sqV, sqw, D.sect, D.sect_toV, sw, D.sect_proj⟩
  let C' : NodalCommonPullbackData U W T k_U k_W :=
    ⟨D.curve, D.proj, D.toU, m ≫ B.toV, D.sqU, sqw, D.sect, D.sect_toU, sw, D.sect_proj⟩
  rw [← transitionOfCommonPullback_of_iso B B' m mv rfl sm sqm,
    ← transitionOfCommonPullback_of_iso C C' n nu nw sn sqn]
  exact transitionOfCommonPullback_triangle (W := W) (r := k_W) D (m ≫ B.toV) sqw sw

/-- On three chart tests the composite of two line transitions equals the transition associated with the composite curve cell. -/
theorem nodalChartTransitionOnScheme_comp (U V W : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve) (k_W : T ⟶ W.curve)
    (e_UV : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve))
    (e_VW : Cell(schemeStack T, X; (schemeStackMap k_V).vcomp V.toCurve,
      (schemeStackMap k_W).vcomp W.toCurve)) :
    (nodalChartTransitionOnScheme U V T k_U k_V e_UV).hom ≫
        (nodalChartTransitionOnScheme V W T k_V k_W e_VW).hom =
      (nodalChartTransitionOnScheme U W T k_U k_W (e_UV ≪≫ e_VW)).hom := by
  let A := nodalCommonPullbackOfCell U V T k_U k_V e_UV
  let B := nodalCommonPullbackOfCell V W T k_V k_W e_VW
  let C := nodalCommonPullbackOfCell U W T k_U k_W (e_UV ≪≫ e_VW)
  let D := A.val
  rw [nodalChartTransitionOnScheme_def, nodalChartTransitionOnScheme_def,
    nodalChartTransitionOnScheme_def]
  apply nodalCommonPullback_comp D B.val C.val
  intro m n mv mp nu np
  have ha := A.property D.curve (𝟙 D.curve)
  have hb := B.property D.curve m
  have hc := C.property D.curve n
  simp only [Category.id_comp] at ha
  rw [mp, mv] at hb
  rw [np, nu] at hc
  have ht := nodalChartRelated_trans U V _ W _ ha hb
  rw [← baseCellOfCurveCell_trans] at ht
  exact nodalChartRelated_unique U W _ hc ht
end HodgeAtoms
