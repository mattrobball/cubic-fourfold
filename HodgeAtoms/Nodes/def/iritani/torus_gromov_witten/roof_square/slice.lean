module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.principal_cartesian
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A morphism between restrictions of the same stack that acts by the
identity on each fixed coordinate is cartesian over the map of bases. -/
theorem isTwoCartesian_of_sliceInclusion {W B : Scheme.{0}} (b : W ⟶ B)
    (P : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let A := (Over.forget W).op.toPseudofunctor.comp P
    let D := (Over.forget B).op.toPseudofunctor.comp P
    ∀ (hA : ∀ V, IsGroupoid (A.obj ⟨V⟩)) (sA : A.IsStack (Scheme.fppfTopology.over W))
      (hD : ∀ V, IsGroupoid (D.obj ⟨V⟩)) (sD : D.IsStack (Scheme.fppfTopology.over B))
      (f : sliceExtension A ⟶ sliceExtension D),
      (∀ (V : Scheme.{0}) (k : V ⟶ W),
        Nonempty (inclFibre (F := A) V k ⋙ (f.app ⟨op V⟩).toFunctor ≅
          inclFibre (F := D) V (k ≫ b))) →
      let M := StackOver.ofSlice A hA sA
      let N := StackOver.ofSlice D hD sD
      ∃ e : f ≫ N.toBase ≅ M.toBase ≫ schemeStackMap b,
        IsTwoCartesianWithCell (F := N.X) (F' := M.X) N.toBase (schemeStackMap b) f M.toBase e := by
  intro A D hA sA hD sD f hf M N
  have lift {T V : Scheme.{0}} {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (x : (totalProj F).Fiber V) (k : V ⟶ T) (hx : SliceExtension.g x = k) :
      ∃ z, (inclFibre (F := F) V k).obj z = x := by
    subst k
    exact ⟨_, SliceExtension.mk_eta x⟩
  have hb : f ≫ N.toBase = M.toBase ≫ schemeStackMap b := by
    refine strongTrans_eq_of_pt (P := yoneda.obj B) ?_
    intro V x
    change SliceExtension.g (F := D) ((f.app ⟨op V⟩).toFunctor.obj x) =
      SliceExtension.g (F := A) x ≫ b
    generalize hk : SliceExtension.g (F := A) x = k
    obtain ⟨z,rfl⟩ := lift (F := A) x k hk
    obtain ⟨i⟩ := hf V k
    exact (SliceExtension.g_eq_of_hom (i.hom.app z)).trans (sliceExtension_g_mk (M₀ := D) (k ≫ b) z)
  refine ⟨eqToIso hb, isTwoCartesian_of_principalCover (M := M.X) (N := N.X)
    (𝟙 W) f M.toBase N.toBase b (eqToIso hb) ?_ ?_⟩
  · intro V x y k hx hy
    rw [Category.comp_id] at hx hy
    obtain ⟨u,rfl⟩ := lift (F := A) x k hx
    obtain ⟨v,rfl⟩ := lift (F := A) y k hy
    obtain ⟨i⟩ := hf V k
    let I := inclFibre (F := A) V k
    let J := inclFibre (F := D) V (k ≫ b)
    have ff := (Functor.FullyFaithful.ofFullyFaithful J).ofIso i.symm
    constructor
    · intro m n h
      obtain ⟨m',rfl⟩ := I.map_surjective m
      obtain ⟨n',rfl⟩ := I.map_surjective n
      exact congrArg I.map (ff.map_injective h)
    · intro m
      obtain ⟨v',hv⟩ := ff.map_surjective m
      exact ⟨I.map v',hv⟩
  · intro V y k hy
    rw [Category.id_comp] at hy
    obtain ⟨z,rfl⟩ := lift (F := D) y (k ≫ b) hy
    obtain ⟨i⟩ := hf V k
    exact ⟨(inclFibre (F := A) V k).obj z,
      (sliceExtension_g_mk (M₀ := A) k z).trans (Category.comp_id k).symm,⟨i.app z⟩⟩

end HodgeAtoms.Stack
