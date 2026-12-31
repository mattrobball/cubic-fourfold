module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_labels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_orders
public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K]
local notation "S" => Spec (CommRingCat.of K)
/-- The component tuple of a chart on a connected fixed component
is independent of the chart up to a permutation fixing labelled slots.
Realizations may be compared after isomorphism in the ambient category. -/
theorem bigJFixed_tuple_constant
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    [ConnectedSpace (StackPoints (StackOver.ofSlice F hG hS).X)]
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofSlice F hG hS))
    {m n s : ℕ} {D : Type} (σ : Fin m → Fin s) (d : Fin s → D) (u : Fin n ↪ Fin s)
    (C : Type) (A : ℕ → D → Type) {M : Type 1} [Category.{0} M]
    (G : F.obj ⟨op (Over.mk (𝟙 S))⟩ ⥤ M) :
    let k := fun j => (Finset.univ.filter fun a => σ a = u j).card
    let T := C × (∀ j, A (k j) (d (u j)))
    let ok := fun (z t : T) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d (u (π j)) = d (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    ∀ (realize : M → T → Prop),
    (∀ {x y t z}, realize x t → realize y z → (x ⟶ y) → ∃ π, ok z t π) →
    let has := fun a t => ∃ x, realize x t ∧ Nonempty (G.obj a ≅ x)
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))]
      (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (x : F.obj ⟨op (Over.mk base)⟩) (r : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        ∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = r ∧
          ∃ t, ∀ p : Over.mk (𝟙 S) ⟶ V, has ((F.map (p ≫ v).op.toLoc).toFunctor.obj x) t) →
    ∀ {a z}, has a z → ∀ b t, has b t → ∃ π, ok z t π := by
  intro k T ok realize compare has chart a z hz
  let rel := fun t z => ∃ π, ok z t π
  refine bigJFixed_slice_labels F hG hS hX has rel ?_ ?_ ?_ chart hz
  · rintro x y w ⟨π,fix,deg,ctr,arm⟩ ⟨τ,fix',deg',ctr',arm'⟩
    refine ⟨π.trans τ,?_,?_,ctr.trans ctr',fun j => (arm j).trans (arm' (π j))⟩
    · intro b j h
      exact (congrArg τ (fix b j h)).trans (fix' b j h)
    · exact fun j => (deg' (π j)).trans (deg j)
  · rintro x y e t ⟨L,hL,⟨l⟩⟩
    exact ⟨L,hL,⟨G.mapIso e.symm ≪≫ l⟩⟩
  · rintro b t z' ⟨L,hL,⟨l⟩⟩ ⟨R,hR,⟨r⟩⟩
    exact compare hL hR (l.inv ≫ r.hom)
end HodgeAtoms
