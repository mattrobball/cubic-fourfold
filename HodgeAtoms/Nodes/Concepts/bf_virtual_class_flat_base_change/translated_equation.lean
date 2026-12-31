module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom
import Mathlib.Tactic.Abel

public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A single translated point gives the tangent correction for every section
of the conormal module simultaneously. -/
theorem normalConeSectionValue_translate
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [IsClosedImmersion c.i]
    (hI : (c.i.conormal.obj).IsQuasicoherent) (V : QuasicoherentSheaf c.U)
    (d : c.i.conormal.obj ⟶ V.obj) (hd : IsChartCotangentDifferential hS a c V.obj d)
    (T : Over c.U) (v : (Scheme.Modules.pullback T.hom).obj V.obj ⟶ 𝟙_ T.left.Modules)
    (z : T ⟶ Over.mk c.i.normalConeToBase) :
    ∃ z' : T ⟶ Over.mk c.i.normalConeToBase, ∀ w : Γ(c.i.conormal.obj, ⊤),
      normalConeSectionValue c.i T z' w =
        (show Γ(T.left, ⊤) from ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
          (T.hom.pullbackSections c.i.conormal.obj ⊤ w)) + normalConeSectionValue c.i T z w := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction T.hom
  let φ := adj.homEquiv V.obj (𝟙_ T.left.Modules) v
  obtain ⟨z', hz⟩ := normalCone_translation_stable_of_isChartCotangentDifferential
    hS a c hI V d hd T φ z
  let P : (T ⟶ Over.mk c.i.normalConeToBase) →
      ((Scheme.Modules.pullback T.hom).obj c.i.conormal.obj ⟶ 𝟙_ T.left.Modules) := fun y =>
    relativeSpecSymmetricAlgebraPullbackHomEquiv c.i.conormal T
      ((show T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj c.i.normalConeOver
          from y) ≫
        (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver)
  have hQ : ∀ y, adj.homEquiv c.i.conormal.obj (𝟙_ T.left.Modules) (P y) =
      relativeSpecSymmetricAlgebraHomEquiv c.i.conormal T
        ((show T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj c.i.normalConeOver
            from y) ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map
              c.i.normalConeToNormalSheafOver) := fun y => by
    simp only [P, relativeSpecSymmetricAlgebraPullbackHomEquiv_apply, adj]
    exact Equiv.apply_symm_apply _ _
  have hP : P z' = (Scheme.Modules.pullback T.hom).map d ≫ v + P z := by
    apply (adj.homEquiv _ _).injective
    refine (hQ z').trans ?_
    refine Eq.trans ?_ (adj.homAddEquiv_add _ _ _ _).symm
    rw [adj.homEquiv_naturality_left d v, hQ]
    simp only [relativeSpecSymmetricAlgebraHomAddEquiv_apply] at hz
    exact hz
  refine ⟨z', fun w => ?_⟩
  simp only [normalConeSectionValue_def, conePointSectionValue_eq]
  change (P z').app ⊤ _ = _ + (P z).app ⊤ _
  rw [hP, Scheme.Modules.Hom.add_app]
  rfl

/-- Any shift of the test section induced by a translation of cone points
and a degree-zero boundary preserves the frame equation. The translation
may come from a second ambient smooth structure on the same immersion. -/
theorem ConePointEquationAt_translate {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} (c : RelativeConeEmbeddingChart p) {n : ℕ}
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (s : Fin n → N.carrier.val.obj (op c.point))
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point)
    (m : N.carrier.val.obj (op x)) (b : N₀.carrier.val.obj (op x))
    (u : Fin n → Γ((Over.mk (c.pointBase φ)).left, ⊤))
    (move : letI := c.isClosedImmersion
            ∀ z : Over.mk (c.pointBase φ) ⟶ Over.mk c.i.normalConeToBase,
              ∃ z' : Over.mk (c.pointBase φ) ⟶ Over.mk c.i.normalConeToBase, ∀ k,
                normalConeSectionValue c.i (Over.mk (c.pointBase φ)) z' (w k) =
                  u k + normalConeSectionValue c.i (Over.mk (c.pointBase φ)) z (w k))
    (hm : ConePointEquationAt c w δ s φ m) :
    ConePointEquationAt c w δ s φ
      (m - (∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid)).obj.obj (op x) from u k) •
          (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k))) +
        δ.val.app (op x) b) := by
  let := c.isClosedImmersion
  obtain ⟨z, a, ha⟩ := (conePointEquationAt_iff c w δ s φ m).mp hm
  obtain ⟨z', hz⟩ := move z
  apply (conePointEquationAt_iff c w δ s φ _).mpr
  refine ⟨z', a - b, ?_⟩
  rw [map_sub, ha]
  let R := (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
    X.isGroupoid)).obj.obj (op x)
  have split (k : Fin n) :
      (show R from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) z' (w k)) •
          (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k)) =
        (show R from u k) • (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k)) +
        (show R from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) z (w k)) •
          (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k)) := by
    rw [hz]
    exact add_smul (show R from u k)
      (show R from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) z (w k))
      (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k))
  rw [Finset.sum_congr rfl (fun k _ => split k), Finset.sum_add_distrib]
  abel

end HodgeAtoms.Stack
