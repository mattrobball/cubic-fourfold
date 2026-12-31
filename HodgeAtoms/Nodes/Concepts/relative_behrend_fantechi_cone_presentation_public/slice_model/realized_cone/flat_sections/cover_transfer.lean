module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Covering families along a geometric morphism

Let `φ` be a geometric morphism from the sheaves on a site `D` to the sheaves on a site `C`, and let
`p b`, `q b` be corresponding families of objects. If some objects `p b` cover the site `C`, then the
corresponding objects `q b` cover the site `D`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w v₁ u₁ t

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The condition on `Z` that the objects `V i` cover `Z`, as a presheaf with at most one section. -/
def coveredPresheaf (K : GrothendieckTopology D) {I : Type t} (V : I → D) : Dᵒᵖ ⥤ Type w where
  obj Z := {_x : PUnit.{w + 1} // Sieve.ofObjects V Z.unop ∈ K Z.unop}
  map {Z Z'} g := ↾fun x => ⟨PUnit.unit, K.superset_covering (by
    rintro W h ⟨i, ⟨k⟩⟩
    exact ⟨i, ⟨k⟩⟩) (K.pullback_stable g.unop x.2)⟩
  map_id _ := by ext x
  map_comp _ _ := by ext x

theorem coveredPresheaf_subsingleton {I : Type t} (V : I → D) (Z : Dᵒᵖ) :
    Subsingleton ((coveredPresheaf K V).obj Z) :=
  ⟨fun _ _ => Subtype.ext rfl⟩

/-- Being covered by the objects `V i` is a local condition. -/
theorem coveredPresheaf_isSheaf {I : Type t} (V : I → D) :
    Presheaf.IsSheaf K (coveredPresheaf K V) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro Z S hS x _
  refine ⟨⟨PUnit.unit, K.transitive hS _ fun W f hf => ?_⟩, fun W f hf => ?_, fun y _ => ?_⟩
  · refine K.superset_covering ?_ (x f hf).2
    rintro W' h ⟨i, ⟨k⟩⟩
    exact ⟨i, ⟨k⟩⟩
  · exact (coveredPresheaf_subsingleton V _).elim _ _
  · exact (coveredPresheaf_subsingleton V _).elim _ _

/-- If the direct image of every sheaf has over `p b` the sections of the sheaf over `q b`, and the
objects `p (X i)` cover the source site, then the objects `q (X i)` cover the target site. -/
theorem coversTop_of_setComparison [HasWeakSheafify K (Type w)]
    (φ : GeometricMorphism J K) {B : Type u₁} [Category.{v₁} B] (p : B ⥤ C) (q : B ⥤ D)
    [p.IsCoverDense J]
    (d : φ.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    {I : Type t} (X : I → B) (hX : J.CoversTop fun i => p.obj (X i)) :
    K.CoversTop fun i => q.obj (X i) := by
  let S : Sheaf K (Type w) := ⟨coveredPresheaf K fun i => q.obj (X i), coveredPresheaf_isSheaf _⟩
  let G : Sheaf J (Type w) := φ.R.obj S
  let σ : ∀ b : B, G.obj.obj (op (p.obj b)) ≃ S.obj.obj (op (q.obj b)) := fun b =>
    ((d.app S).app (op b)).toEquiv
  have hsub : ∀ c : C, Subsingleton (G.obj.obj (op c)) := fun c =>
    ⟨fun x y => Functor.IsCoverDense.ext p (K := J) G c fun b f =>
      (σ b).injective ((coveredPresheaf_subsingleton _ _).elim _ _)⟩
  have hX' : ∀ i, Nonempty (G.obj.obj (op (p.obj (X i)))) := fun i =>
    ⟨(σ (X i)).symm ⟨PUnit.unit, K.superset_covering
      (by intro W f _; exact ⟨i, ⟨f⟩⟩) (K.top_mem _)⟩⟩
  have hG : ∀ c : C, Nonempty (G.obj.obj (op c)) := by
    intro c
    let s := fun i => (hX' i).some
    have hsh := (isSheaf_iff_isSheaf_of_type J G.obj).1 G.property _ (hX c)
    have hl : ∀ {c' : C} (f : c' ⟶ c), (Sieve.ofObjects (fun i => p.obj (X i)) c).arrows f →
        Nonempty (G.obj.obj (op c')) := by
      rintro c' f ⟨i, ⟨k⟩⟩
      exact ⟨G.obj.map k.op (s i)⟩
    exact ⟨hsh.amalgamate (fun c' f hf => (hl f hf).some)
      fun _ _ _ _ _ _ _ _ _ _ => (hsub _).elim _ _⟩
  let γ : ⊤_ (Sheaf J (Type w)) ⟶ G :=
    ⟨{ app := fun c => ↾fun _ => (hG c.unop).some
       naturality := fun c c' f => by ext x; exact (hsub _).elim _ _ }⟩
  haveI := φ.preservesFiniteLimits
  let δ : ⊤_ (Sheaf K (Type w)) ⟶ S :=
    (PreservesTerminal.iso φ.L).inv ≫ (φ.adj.homEquiv _ _).symm γ
  intro Z
  let y := (presheafToSheaf K (Type w)).obj (yoneda.obj Z)
  let z : y.obj.obj (op Z) :=
    ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Z)).app (op Z) (𝟙 Z)
  exact ((terminal.from y ≫ δ).hom.app (op Z) z).2

end HodgeAtoms.Stack
