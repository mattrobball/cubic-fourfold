module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ordered_cech_complex_public.orderedCechDegree

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

/-- The degree-`q` ordered Čech group in its explicit form: the abelian group of families
`(s_t)`, indexed by the order embeddings `t : Fin (q + 1) ↪o ι`, with `s_t` a section of `F` on
the infimum of the opens `U (t i)`, is isomorphic to `orderedCechDegree F U q`. The component of
the image of `s` at a strictly increasing tuple `a` is `s` at `a` (as an order embedding),
restricted along the equality of the infimum and the categorical product of the `U (a j)`. -/
@[blueprint "def.ordered_cech_complex.degree_iso"]
noncomputable def orderedCechDegreeIso {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]
    (F : X.Presheaf AddCommGrpCat.{max v w}) (U : ι → Opens X) (q : ℕ) :
    AddCommGrpCat.of (∀ t : Fin (q + 1) ↪o ι, F.obj (op (⨅ a : Fin (q + 1), U (t a)))) ≅
      orderedCechDegree F U q where
  hom := TauCeti.CategoryTheory.strictMonoCechComplexLift U F fun a =>
    AddCommGrpCat.ofHom (Pi.evalAddMonoidHom
      (fun t : Fin (q + 1) ↪o ι => F.obj (op (⨅ i : Fin (q + 1), U (t i))))
      (OrderEmbedding.ofStrictMono a.1 a.2)) ≫
    F.map (homOfLE (le_iInf fun i => (Pi.π (fun j => U (a.1 j)) i).le)).op
  inv := AddCommGrpCat.ofHom
    { toFun := fun x t => (TauCeti.CategoryTheory.strictMonoCechComplexπ U F
          (⟨t, t.strictMono⟩ : {a : Fin (q + 1) → ι // StrictMono a}) ≫
        F.map (homOfLE (Pi.lift (fun j => homOfLE (iInf_le (fun i => U (t i)) j)) :
          (⨅ i, U (t i)) ⟶ ∏ᶜ fun j => U (t j)).le).op).hom x
      map_zero' := by funext t; simp
      map_add' := by intro x y; funext t; simp }
  hom_inv_id := by
    ext x t
    change (F.map _).hom ((TauCeti.CategoryTheory.strictMonoCechComplexLift U F _ ≫
      TauCeti.CategoryTheory.strictMonoCechComplexπ U F
        (⟨t, t.strictMono⟩ : {a : Fin (q + 1) → ι // StrictMono a})).hom x) = x t
    rw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
    change (F.map _ ≫ F.map _).hom (x t) = x t
    rw [← F.map_comp]
    exact congrArg (fun g => (F.map g).hom (x t)) (Subsingleton.elim _ (𝟙 _)) |>.trans (by simp)
  inv_hom_id := by
    refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U F fun a => ?_
    erw [Category.assoc, TauCeti.CategoryTheory.strictMonoCechComplexLift_π, Category.id_comp]
    ext x
    change ((TauCeti.CategoryTheory.strictMonoCechComplexπ U F a ≫ F.map _) ≫ F.map _).hom x = _
    have h : ∀ {V : Opens X} (g : op V ⟶ op V), F.map g = 𝟙 _ := fun g => by
      rw [Subsingleton.elim g (𝟙 _), F.map_id]
    erw [Category.assoc, ← F.map_comp, h, Category.comp_id]

end
