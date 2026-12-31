module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.hom_ext
public section
open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
theorem seidelClassifyingCell {W : Scheme.{0}} {F : SchPseudofunctor.{0}}
    {a b : (schemeStack W).toSchPseudofunctor ⟶ F} (Γ Δ : a ⟶ b)
    (h : (Γ.as.app (LocallyDiscrete.mk (op W))).toNatTrans.app
          (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op W)) from ⟨⟨𝟙 W⟩⟩) =
        (Δ.as.app (LocallyDiscrete.mk (op W))).toNatTrans.app
          (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op W)) from ⟨⟨𝟙 W⟩⟩)) :
    Γ = Δ := by
  ext B t
  obtain ⟨V₀op⟩ := B
  obtain ⟨V⟩ := V₀op
  obtain ⟨⟨g⟩⟩ := t
  change V ⟶ W at g
  let γ : LocallyDiscrete.mk (op W) ⟶ LocallyDiscrete.mk (op V) := ⟨g.op⟩
  have hΓ := congrArg (fun m => m.toNatTrans.app
    (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op W)) from ⟨⟨𝟙 W⟩⟩)) (Γ.as.naturality γ)
  have hΔ := congrArg (fun m => m.toNatTrans.app
    (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op W)) from ⟨⟨𝟙 W⟩⟩)) (Δ.as.naturality γ)
  have key := (cancel_mono (((Cat.Hom.toNatIso (b.naturality γ)).app
      (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op W)) from ⟨⟨𝟙 W⟩⟩)).hom)).mp
    (hΓ.trans ((congrArg (fun z => (a.naturality γ).hom.toNatTrans.app
      (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op W)) from ⟨⟨𝟙 W⟩⟩) ≫ (F.map γ).toFunctor.map z) h).trans
      hΔ.symm))
  have e : (((schemeStack W).toSchPseudofunctor.map γ).toFunctor.obj
      (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op W)) from ⟨⟨𝟙 W⟩⟩)) =
      (show (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op V)) from ⟨⟨g⟩⟩) := by
    apply ULift.ext
    apply Discrete.ext
    exact Category.comp_id g
  have transport : ∀ X Y : (schemeStack W).toSchPseudofunctor.obj (LocallyDiscrete.mk (op V)),
      X = Y → (Γ.as.app (LocallyDiscrete.mk (op V))).toNatTrans.app X =
          (Δ.as.app (LocallyDiscrete.mk (op V))).toNatTrans.app X →
        (Γ.as.app (LocallyDiscrete.mk (op V))).toNatTrans.app Y =
          (Δ.as.app (LocallyDiscrete.mk (op V))).toNatTrans.app Y := by
    rintro X _ rfl h
    exact h
  exact transport _ _ e key

theorem seidelSliceRigid {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} {T : Scheme.{0}} (g : T ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩) (h : Subsingleton (x ⟶ x)) :
    Subsingleton (SliceExtension.mk g x ⟶ SliceExtension.mk g x) := by
  let a := SliceExtension.mk g x
  suffices ∀ u : a ⟶ a, u = 𝟙 a from ⟨fun u v => (this u).trans (this v).symm⟩
  intro u
  apply SliceExtension.hom_ext
  have : (totalProj F).IsHomLift (𝟙 T) u.1 := u.2
  have hu := IsHomLift.fac' (totalProj F) (𝟙 T) u.1
  refine Pseudofunctor.CoGrothendieck.Hom.ext u.1 _ ?_ ?_
  · apply Over.OverMorphism.ext
    exact hu
  · have he : u.val.base = 𝟙 _ := by
      apply Over.OverMorphism.ext
      exact hu
    let j := (Cat.Hom.toNatIso (F.mapId ⟨op (Over.mk g)⟩)).app x
    have eq : (F.map u.val.base.op.toLoc).toFunctor.obj x ≅ x :=
      eqToIso (by rw [he]; rfl) ≪≫ j
    apply (cancel_mono eq.hom).mp
    exact h.elim _ _

theorem seidelMonoCell
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C : Over (Spec (.of ℂ)))
    (L : (schemeStack C.left).toSchPseudofunctor ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op C⟩)
    (hL : letI := degreeStableMapProperty_isClosed Y n β
      Nonempty ((L.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
        SliceExtension.mk (F := (degreeStableMapProperty Y n β).fullsubcategory) C.hom η)) :
    letI := degreeStableMapProperty_isClosed Y n β
    Mono η.obj.of.obj.map → Subsingleton (L ⟶ L) := by
  intro hmono
  letI := degreeStableMapProperty_isClosed Y n β
  obtain ⟨e⟩ := hL
  have hi : Subsingleton (η ⟶ η) := by
    refine ⟨fun a b => ?_⟩
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact (PrestableMap.subsingleton_hom_of_mono η.obj.of.obj η.obj.of.obj).elim _ _
  have hr := seidelSliceRigid (F := (degreeStableMapProperty Y n β).fullsubcategory) C.hom η hi
  refine ⟨fun a b => seidelClassifyingCell a b ?_⟩
  apply (Iso.homCongr e e).injective
  exact hr.elim _ _

end HodgeAtoms.Stack
