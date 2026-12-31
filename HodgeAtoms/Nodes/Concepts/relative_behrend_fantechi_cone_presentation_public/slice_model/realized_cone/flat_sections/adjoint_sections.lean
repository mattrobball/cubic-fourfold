module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.moduleMap_of_coverDense

/-!
# Maps out of a left adjoint, on a dense family of objects

Let `P` be left adjoint to `G`, between categories of sheaves of modules on two sites, and suppose
that the sections of `G N` over the objects `p b` of a dense family are the sections of `N` over
objects `q b`. Then maps out of `P E` are the natural linear families of maps from the sections of
`E` over `p b` to the sections of the target over `q b`.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v₁ u₁

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J RingCat.{w}} {T : Sheaf K RingCat.{w}}
  {P : SheafOfModules.{w} R ⥤ SheafOfModules.{w} T} {G : SheafOfModules.{w} T ⥤ SheafOfModules.{w} R}
  {B : Type u₁} [Category.{v₁} B] (p : B ⥤ C) (q : B ⥤ D)

/-- The value of a map out of `P E` on the section given by the unit is the value of its
transpose. -/
theorem adjoint_section_value (A : P ⊣ G)
    (e : ∀ (N : SheafOfModules.{w} T) (b : B), (G.obj N).val.obj (op (p.obj b)) ≃+
      N.val.obj (op (q.obj b)))
    (he : ∀ {N N' : SheafOfModules.{w} T} (ψ : N ⟶ N') (b : B)
      (x : (G.obj N).val.obj (op (p.obj b))),
      e N' b ((G.map ψ).val.app (op (p.obj b)) x) = ψ.val.app (op (q.obj b)) (e N b x))
    {E : SheafOfModules.{w} R} {N : SheafOfModules.{w} T} (t : P.obj E ⟶ N) (b : B)
    (m : E.val.obj (op (p.obj b))) :
    t.val.app (op (q.obj b)) (e _ b ((A.unit.app E).val.app (op (p.obj b)) m)) =
      e N b ((A.homEquiv E N t).val.app (op (p.obj b)) m) := by
  refine (he t b _).symm.trans (congrArg (e N b) ?_)
  rw [Adjunction.homEquiv_unit]
  rfl

/-- The section of `P E` given by the unit is natural in `E`. -/
theorem adjoint_section_natural (A : P ⊣ G)
    (e : ∀ (N : SheafOfModules.{w} T) (b : B), (G.obj N).val.obj (op (p.obj b)) ≃+
      N.val.obj (op (q.obj b)))
    (he : ∀ {N N' : SheafOfModules.{w} T} (ψ : N ⟶ N') (b : B)
      (x : (G.obj N).val.obj (op (p.obj b))),
      e N' b ((G.map ψ).val.app (op (p.obj b)) x) = ψ.val.app (op (q.obj b)) (e N b x))
    {E E' : SheafOfModules.{w} R} (f : E ⟶ E') (b : B) (m : E.val.obj (op (p.obj b))) :
    (P.map f).val.app (op (q.obj b)) (e _ b ((A.unit.app E).val.app (op (p.obj b)) m)) =
      e _ b ((A.unit.app E').val.app (op (p.obj b)) (f.val.app (op (p.obj b)) m)) := by
  refine (he (P.map f) b _).symm.trans (congrArg (e _ b) ?_)
  exact (congrArg (fun z : E ⟶ G.obj (P.obj E') => z.val.app (op (p.obj b)) m)
    (A.unit.naturality f)).symm

variable [p.IsCoverDense J] [p.Full] [p.Faithful]

/-- Two maps out of `P E` with the same values on the sections given by the unit are equal. -/
theorem adjoint_hom_ext (A : P ⊣ G)
    (e : ∀ (N : SheafOfModules.{w} T) (b : B), (G.obj N).val.obj (op (p.obj b)) ≃+
      N.val.obj (op (q.obj b)))
    (he : ∀ {N N' : SheafOfModules.{w} T} (ψ : N ⟶ N') (b : B)
      (x : (G.obj N).val.obj (op (p.obj b))),
      e N' b ((G.map ψ).val.app (op (p.obj b)) x) = ψ.val.app (op (q.obj b)) (e N b x))
    {E : SheafOfModules.{w} R} {N : SheafOfModules.{w} T} (t t' : P.obj E ⟶ N)
    (h : ∀ (b : B) (m : E.val.obj (op (p.obj b))),
      t.val.app (op (q.obj b)) (e _ b ((A.unit.app E).val.app (op (p.obj b)) m)) =
        t'.val.app (op (q.obj b)) (e _ b ((A.unit.app E).val.app (op (p.obj b)) m))) : t = t' := by
  refine (A.homEquiv E N).injective (SheafOfModules.hom_ext ?_)
  refine moduleMap_ext_of_coverDense (J := J) p (G.obj N).isSheaf _ _
    fun b m => (e N b).injective ?_
  exact (adjoint_section_value p q A e he t b m).symm.trans
    ((h b m).trans (adjoint_section_value p q A e he t' b m))

/-- A natural linear family of maps from the sections of `E` over `p b` to the sections of `N` over
`q b` comes from a map `P E ⟶ N`. -/
theorem exists_adjoint_hom (A : P ⊣ G)
    (e : ∀ (N : SheafOfModules.{w} T) (b : B), (G.obj N).val.obj (op (p.obj b)) ≃+
      N.val.obj (op (q.obj b)))
    (he : ∀ {N N' : SheafOfModules.{w} T} (ψ : N ⟶ N') (b : B)
      (x : (G.obj N).val.obj (op (p.obj b))),
      e N' b ((G.map ψ).val.app (op (p.obj b)) x) = ψ.val.app (op (q.obj b)) (e N b x))
    (hr : ∀ (N : SheafOfModules.{w} T) {b b' : B} (g : b' ⟶ b)
      (x : (G.obj N).val.obj (op (p.obj b))),
      e N b' ((G.obj N).val.map (p.map g).op x) = N.val.map (q.map g).op (e N b x))
    (ρ : ∀ b : B, R.obj.obj (op (p.obj b)) → T.obj.obj (op (q.obj b)))
    (hs : ∀ (N : SheafOfModules.{w} T) (b : B) (r : R.obj.obj (op (p.obj b)))
      (x : (G.obj N).val.obj (op (p.obj b))), e N b (r • x) = ρ b r • e N b x)
    (E : SheafOfModules.{w} R) (N : SheafOfModules.{w} T)
    (β : ∀ b : B, E.val.obj (op (p.obj b)) →+ N.val.obj (op (q.obj b)))
    (h1 : ∀ {b b' : B} (g : b' ⟶ b) (m : E.val.obj (op (p.obj b))),
      β b' (E.val.map (p.map g).op m) = N.val.map (q.map g).op (β b m))
    (h2 : ∀ (b : B) (r : R.obj.obj (op (p.obj b))) (m : E.val.obj (op (p.obj b))),
      β b (r • m) = ρ b r • β b m) :
    ∃ t : P.obj E ⟶ N, ∀ (b : B) (m : E.val.obj (op (p.obj b))),
      t.val.app (op (q.obj b)) (e _ b ((A.unit.app E).val.app (op (p.obj b)) m)) = β b m := by
  let α : ∀ b : B, E.val.obj (op (p.obj b)) →+ (G.obj N).val.obj (op (p.obj b)) := fun b =>
    (e N b).symm.toAddMonoidHom.comp (β b)
  have hα : ∀ b m, e N b (α b m) = β b m := fun b m => (e N b).apply_symm_apply _
  obtain ⟨a, ha⟩ := exists_moduleMap_of_coverDense (J := J) p E.val (G.obj N).val (G.obj N).isSheaf α
    (fun {b b'} g m => (e N b').injective
      ((hα b' _).trans ((h1 g m).trans
        ((congrArg (N.val.map (q.map g).op) (hα b m).symm).trans (hr N g (α b m)).symm))))
    (fun b r m => (e N b).injective
      ((hα b _).trans ((h2 b r m).trans
        ((congrArg (fun z => ρ b r • z) (hα b m).symm).trans (hs N b r (α b m)).symm))))
  refine ⟨(A.homEquiv E N).symm ⟨a⟩, fun b m => ?_⟩
  refine (adjoint_section_value p q A e he _ b m).trans ?_
  rw [Equiv.apply_symm_apply]
  exact (congrArg (e N b) (ha b m)).trans (hα b m)

end HodgeAtoms.Stack
