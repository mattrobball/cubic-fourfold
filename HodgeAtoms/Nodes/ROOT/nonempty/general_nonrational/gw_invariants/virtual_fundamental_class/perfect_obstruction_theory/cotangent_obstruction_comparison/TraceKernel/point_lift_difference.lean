module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.factored_generator_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.invertible_square
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.over_point_ext.api
public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- To compare the restrictions of two local splittings after duality it
suffices to compare their values on pulled back differential generators. -/
theorem traceKernel_point_lift_difference
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R A : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    (ψ : A ⟶ R) (p : RingedToposMorphism R T) :
    let Ω := (sheafDifferentialPair ψ).1
    let N := (modulePullback R T p).obj Ω
    ∀ (W : SheafOfModules.{u+1} (ringCatSheaf T)) [ExactPairing W N]
      {U M : SheafOfModules.{u+1} (ringCatSheaf T)} (i : M ⟶ U)
      {V V₁ V₂ : D} (a : V ⟶ V₁) (b : V ⟶ V₂)
      (s : N.over V₁ ⟶ U.over V₁) (t : N.over V₂ ⟶ U.over V₂)
      (z : (W ⊗ M).val.obj (op V)),
      (∀ {L : D} (h : L ⟶ V) (Z : C)
        (q : (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj
          (yoneda.obj Z))).obj.obj (op L)) (r : R.obj.obj (op Z)),
        let n := modulePullbackPointValue p Ω q ((sheafDifferentialPair ψ).2.d r)
        @Sub.sub (U.val.obj (op L)) _ ((s.val.app (op (Over.mk (h ≫ a)))).hom n)
          ((t.val.app (op (Over.mk (h ≫ b)))).hom n) =
          (i.val.app (op L)).hom
            (((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom).val.app (op L)
              ((μ (SheafOfModules.forget (ringCatSheaf T)) N (W ⊗ M)).app (op L)
                (n ⊗ₜ[T.obj.obj (op L)] (W ⊗ M).val.map h.op z)))) →
      @Sub.sub ((W ⊗ U).val.obj (op V)) _
        ((W ⊗ U).val.map a.op ((exists_localHom_sections W N).choose U V₁ s))
        ((W ⊗ U).val.map b.op ((exists_localHom_sections W N).choose U V₂ t)) =
          (W ◁ i).val.app (op V) z := by
  intro Ω N W hW U M i V V₁ V₂ a b s t z hst
  let v := (exists_localHom_sections W N).choose
  obtain ⟨s',hs⟩ := (v U V).surjective ((W ⊗ U).val.map a.op (v U V₁ s))
  obtain ⟨t',ht⟩ := (v U V).surjective ((W ⊗ U).val.map b.op (v U V₂ t))
  let Q (L : D) (n : N.val.obj (op L)) := ∃ (Z : C)
    (q : (p.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj
      (yoneda.obj Z))).obj.obj (op L)) (r : R.obj.obj (op Z)),
    modulePullbackPointValue p Ω q ((sheafDifferentialPair ψ).2.d r) = n
  refine (congrArg₂ (· - ·) hs.symm ht.symm).trans
    (localHom_sections_sub_of_generators W N i V Q ?_ s' t' z ?_)
  · intro x y hxy
    exact traceKernel_over_point_ext ψ p V x y fun L Z q r =>
      hxy L.unop.hom _ ⟨Z,q,r,rfl⟩
  · intro L h n hn
    obtain ⟨Z,q,r,hr⟩ := hn
    subst n
    have hh := hst h Z q r
    dsimp only at hh
    rw [localHom_sections_value W N U (h ≫ a) s, localHom_sections_value W N U (h ≫ b) t,
      op_comp, op_comp, PresheafOfModules.map_comp_apply, PresheafOfModules.map_comp_apply] at hh
    rw [localHom_sections_value W N U h s', localHom_sections_value W N U h t']
    exact (by unfold v at hs ht; rw [hs,ht]; exact hh)

end HodgeAtoms.Stack
