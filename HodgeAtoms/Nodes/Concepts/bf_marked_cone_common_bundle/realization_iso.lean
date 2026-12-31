module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.test_sections

public section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace HodgeAtoms.Stack

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} (M N : SheafOfModules.{1} R)

/-- Linear identifications on all tests commuting with restriction give
a sheaf isomorphism with the prescribed sections. -/
theorem markedSemilinearIso
    (a : ∀ V : C, M.val.obj (op V) ≃+ N.val.obj (op V))
    (ha : ∀ {V W : C} (f : W ⟶ V) x, a W (M.val.map f.op x) = N.val.map f.op (a V x))
    (hs : ∀ V (r : R.obj.obj (op V)) x, a V (r • x) = r • a V x) :
    ∃ e : M ≅ N, ∀ V x, e.hom.val.app (op V) x = a V x := by
  let b (V : Cᵒᵖ) : M.val.obj V ≃ₗ[R.obj.obj V] N.val.obj V :=
    { (a V.unop) with map_smul' := hs V.unop }
  let i : M.val ≅ N.val := PresheafOfModules.isoMk (fun V => (b V).toModuleIso) (by
    intro V W f
    ext x
    exact ha f.unop x)
  exact ⟨(SheafOfModules.fullyFaithfulForget R).preimageIso i, fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two realizations of one quasi-coherent module on isomorphic test
functors agree by a linear isomorphism carrying the evaluations. -/
theorem markedRealizationIso {U : Scheme.{0}} {P Q : C ⥤ Over U} (i : Q ≅ P)
    (L : QuasicoherentSheaf U)
    (r : ∀ V, R.obj.obj (op V) → Γ((P.obj V).left, ⊤))
    (t : ∀ V, R.obj.obj (op V) → Γ((Q.obj V).left, ⊤))
    (a : ∀ V, M.val.obj (op V) ≃+ Γ((pullback (P.obj V).hom).obj L.obj, ⊤))
    (b : ∀ V, N.val.obj (op V) ≃+ Γ((pullback (Q.obj V).hom).obj L.obj, ⊤))
    (hr : ∀ V c, (i.hom.app V).left.appTop.hom (r V c) = t V c)
    (ha : ∀ {V W} (f : W ⟶ V) x, a W (M.val.map f.op x) =
        bigSectionsRestrict L.obj (P.map f) (a V x))
    (hb : ∀ {V W} (f : W ⟶ V) x, b W (N.val.map f.op x) =
        bigSectionsRestrict L.obj (Q.map f) (b V x))
    (h₁ : ∀ V (c : R.obj.obj (op V)) s, a V (c • s) = r V c • a V s)
    (h₂ : ∀ V (c : R.obj.obj (op V)) s, b V (c • s) = t V c • b V s) :
    ∃ e : M ≅ N, (∀ V s, b V (e.hom.val.app (op V) s) =
        bigSectionsRestrict L.obj (i.hom.app V) (a V s)) ∧
      ∀ {V W : C} (f : W ⟶ V)
        (x : P.obj V ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op L)).X) s,
        (relativeSpecSymmetricAlgebraPullbackHomEquiv L (Q.obj W)
          (Q.map f ≫ i.hom.app V ≫ x)).app ⊤ (b W (e.hom.val.app (op W) s)) =
          (i.hom.app W).left.appTop.hom
            ((relativeSpecSymmetricAlgebraPullbackHomEquiv L (P.obj W) (P.map f ≫ x)).app ⊤ (a W s)) := by
  obtain ⟨u, hu, hs, -, hv⟩ := markedTestSections i L
  let d (V : C) := ((a V).trans (u V)).trans (b V).symm
  have hd (V : C) s : b V (d V s) = u V (a V s) := (b V).apply_symm_apply _
  have hn : ∀ {V W} (f : W ⟶ V) x, d W (M.val.map f.op x) = N.val.map f.op (d V x) := by
    intro V W f x
    apply (b W).injective
    rw [hd, ha, hu, hb, hd]
  have hl : ∀ V (c : R.obj.obj (op V)) s, d V (c • s) = c • d V s := by
    intro V c s
    apply (b V).injective
    rw [hd, h₁, hs, hr, h₂, hd]
  obtain ⟨e, he⟩ := markedSemilinearIso M N d hn hl
  have H V s : b V (e.hom.val.app (op V) s) = bigSectionsRestrict L.obj (i.hom.app V) (a V s) :=
    (congrArg (b V) (he V s)).trans ((hd V s).trans (hv V _))
  refine ⟨e, H, ?_⟩
  intro V W f x s
  rw [H]
  exact markedFunctionalPair i L f x _ rfl _

end HodgeAtoms.Stack
