module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_map_to_space
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.obj_data.atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Uniqueness half of the reverse comparison for maps to a space: morphisms to the
discrete stack of an algebraic space agreeing on the atlas point over the atlas scheme
are equal. Step of
`def.stack_layer.stacks_bridge.stack_map_to_space_restriction_full`. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_map_to_space_unique"]
theorem stackHom_to_space_eq_of_atlas_pt {S : Scheme.{u}} (X : StackOver S)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (p q : StackOver.Hom X (StackOver.ofAlgSpace M))
    (h : pt M.left.obj ((p.left.app (.mk (op A.U))).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) =
      pt M.left.obj ((q.left.app (.mk (op A.U))).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))) :
    p = q := by
  have hatlas_iso : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      ((X.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) ≅
      ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
    intro T s
    have h1 := (Cat.Hom.toNatIso (A.map.naturality s.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    refine h1.symm ≪≫ eqToIso (congrArg ((A.map.app (.mk (op T))).toFunctor.obj) ?_)
    apply pt_injective
    show pt (yoneda.obj A.U)
        (((CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj A.U)).map
          s.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) = s
    rw [pt_map (yoneda.obj A.U) s (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)]
    have hpt : pt (yoneda.obj A.U)
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) = 𝟙 A.U := rfl
    rw [hpt]
    simp
  have hpt_pullback : ∀ (r : X.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) {T V : Scheme.{u}} (σ : V ⟶ T)
      (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      pt M.left.obj ((r.app (.mk (op V))).toFunctor.obj
          ((X.X.toSchPseudofunctor.map σ.op.toLoc).toFunctor.obj x)) =
        M.left.obj.map σ.op (pt M.left.obj ((r.app (.mk (op T))).toFunctor.obj x)) := by
    intro r T V σ x
    have hnat := (Cat.Hom.toNatIso (r.naturality σ.op.toLoc)).app x
    exact (hom_eq M.left.obj hnat.hom).trans (pt_map M.left.obj σ _)
  have hpt_iso : ∀ (r : X.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) {T : Scheme.{u}}
      {x y : X.X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y),
      pt M.left.obj ((r.app (.mk (op T))).toFunctor.obj x) =
        pt M.left.obj ((r.app (.mk (op T))).toFunctor.obj y) := by
    intro r T x y e
    exact hom_eq M.left.obj ((r.app (.mk (op T))).toFunctor.map e.hom)
  have hM : Presheaf.IsSheaf Scheme.fppfTopology M.left.obj := M.left.property.isSheaf
  have heq_of_cover : ∀ {T V : Scheme.{u}} (σ : V ⟶ T), Etale σ → Surjective σ →
      ∀ {s₁ s₂ : M.left.obj.obj (op T)},
        M.left.obj.map σ.op s₁ = M.left.obj.map σ.op s₂ → s₁ = s₂ := by
    intro T V σ hEt hSur s₁ s₂ h
    haveI := hEt
    haveI := hSur
    have hcov : Presieve.ofArrows (fun _ : PUnit.{u + 1} => V) (fun _ => σ) ∈
        Scheme.fppfPrecoverage T := by
      rw [Presieve.ofArrows_pUnit]
      exact Scheme.Hom.singleton_mem_fppfPrecoverage σ
    have hsep := (((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology M.left.obj).1
      hM).isSeparated _ (Precoverage.generate_mem_toGrothendieck hcov))
    exact (Presieve.isSeparatedFor_iff_generate.2 hsep).ext (by
      rintro _ _ ⟨i⟩; exact h)
  have hpt_eq : ∀ {T : Scheme.{u}} (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      pt M.left.obj ((p.left.app (.mk (op T))).toFunctor.obj x) =
        pt M.left.obj ((q.left.app (.mk (op T))).toFunctor.obj x) := by
    intro T x
    obtain ⟨cov, e, s, ε, heEt, heSur⟩ := atlasLift_exists A x
    have key : ∀ (r : X.X.toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor),
        pt M.left.obj ((r.app (.mk (op cov))).toFunctor.obj
            ((A.map.app (.mk (op cov))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩))) =
          M.left.obj.map e.op (pt M.left.obj ((r.app (.mk (op T))).toFunctor.obj x)) := by
      intro r
      exact (hpt_iso r ε).trans (hpt_pullback r e x)
    have hatlas : ∀ (r : X.X.toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor),
        pt M.left.obj ((r.app (.mk (op cov))).toFunctor.obj
            ((A.map.app (.mk (op cov))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩))) =
          M.left.obj.map s.op (pt M.left.obj ((r.app (.mk (op A.U))).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))) := by
      intro r
      exact (hpt_iso r (hatlas_iso s).symm).trans
        (hpt_pullback r s ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
    apply heq_of_cover e heEt heSur
    calc M.left.obj.map e.op (pt M.left.obj ((p.left.app (.mk (op T))).toFunctor.obj x))
        = pt M.left.obj ((p.left.app (.mk (op cov))).toFunctor.obj
            ((A.map.app (.mk (op cov))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩))) :=
          (key (p.left : X.X.toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor)).symm
      _ = M.left.obj.map s.op (pt M.left.obj ((p.left.app (.mk (op A.U))).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))) :=
          hatlas (p.left : X.X.toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor)
      _ = M.left.obj.map s.op (pt M.left.obj ((q.left.app (.mk (op A.U))).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))) :=
          congrArg (M.left.obj.map s.op) h
      _ = pt M.left.obj ((q.left.app (.mk (op cov))).toFunctor.obj
            ((A.map.app (.mk (op cov))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (cov ⟶ A.U)) from ⟨⟨s⟩⟩))) :=
          (hatlas (q.left : X.X.toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor)).symm
      _ = M.left.obj.map e.op (pt M.left.obj ((q.left.app (.mk (op T))).toFunctor.obj x)) :=
          key (q.left : X.X.toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace M).X.toSchPseudofunctor)
  have hleft : (p.left : X.X.toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M).X.toSchPseudofunctor) =
      (q.left : X.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor) :=
    strongTrans_eq_of_pt (fun T x => hpt_eq x)
  obtain ⟨pl, pw⟩ := p
  obtain ⟨ql, qw⟩ := q
  have hl : pl = ql := hleft
  subst hl
  congr
  exact Subsingleton.elim _ _

end HodgeAtoms.Stack.StacksBridge
