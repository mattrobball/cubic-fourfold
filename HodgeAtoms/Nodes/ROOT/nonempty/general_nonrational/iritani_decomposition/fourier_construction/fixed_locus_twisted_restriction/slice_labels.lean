module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_constant
public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "S" => Spec (CommRingCat.of K)
/-- A label determined up to a transitive relation by the complex fibre
and locally realized on smooth neighbourhoods stays in the same class
throughout a connected finite type stack. -/
theorem bigJFixed_slice_labels
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    [ConnectedSpace (StackPoints (StackOver.ofSlice F hG hS).X)]
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofSlice F hG hS))
    {T : Type} (has : F.obj ⟨op (Over.mk (𝟙 S))⟩ → T → Prop) (rel : T → T → Prop)
    (trans : ∀ {a b c}, rel a b → rel b c → rel a c)
    (iso : ∀ {a b}, (a ≅ b) → ∀ t, has a t → has b t)
    (compare : ∀ a t u, has a t → has a u → rel t u)
    (chart : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
      (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (x : F.obj ⟨op (Over.mk base)⟩) (r : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        ∃ s : Over.mk (𝟙 S) ⟶ V, s ≫ v = r ∧
          ∃ t, ∀ w : Over.mk (𝟙 S) ⟶ V, has ((F.map (w ≫ v).op.toLoc).toFunctor.obj x) t)
    {a z} (hz : has a z) :
    ∀ b t, has b t → rel t z := by
  let P := fun b => ∀ t, has b t → rel t z
  suffices h : ∀ a b, P a → P b from fun b => h a b (fun t ht => compare a t z ht hz)
  refine bigJFixed_slice_constant F hG hS hX P ?_ ?_
  · intro x y e
    exact ⟨fun h t ht => h t (iso e.symm t ht),fun h t ht => h t (iso e t ht)⟩
  intro R _ _ conn base ft x u v
  let U := Over.mk base
  have : ConnectedSpace U.left := conn
  have : LocallyOfFiniteType U.hom := ft
  let y := fun w : Over.mk (𝟙 S) ⟶ U => (F.map w.op.toLoc).toFunctor.obj x
  refine bigJFixed_smooth_constant U (fun w => P (y w)) ?_ u v
  intro r
  obtain ⟨V,g,sm,s,eq,k,hk⟩ := chart R base x r
  have hr : has (y r) k := eq ▸ hk s
  refine ⟨V,g,sm,s,eq,fun w => ?_⟩
  exact ⟨fun h t ht => trans (compare _ t k ht hr) (h k (hk w)),
    fun h t ht => trans (compare _ t k ht (hk w)) (h k hr)⟩
end HodgeAtoms
