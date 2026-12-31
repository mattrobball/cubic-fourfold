module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.twoTermPullback

public noncomputable section
open CategoryTheory CategoryTheory.Limits HodgeAtoms.Stack
namespace HodgeAtoms

variable {V E : Type*} [Category* V] [Category* E] [Abelian V] [Preadditive E]
    (P A : V ⥤ E) [P.Additive] [A.Additive] {G H : E ⥤ V}
    {C D : CochainComplex V ℤ} (e : C ⟶ D)
    (b : ∀ i, P.obj (C.X i) ≅ A.obj (C.X i))
    (hl : ∀ i, P.map (C.d i (i+1)) ≫ (b (i+1)).hom = (b i).hom ≫ A.map (C.d i (i+1)))

include hl in
/-- For a degreewise epic quasi-isomorphism to a complex zero below minus one,
invertible above minus one, two additive left adjoints inherit the intertwining
isomorphisms of the source complex on each target term. -/
theorem truncatedProjectionQuotient [QuasiIso e] [D.IsStrictlyGE (-1)] [∀ i, Epi (e.f i)]
    (p : P ⊣ G) (a : A ⊣ H) (hgt : ∀ i : ℤ, -1 < i → IsIso (e.f i)) (i : ℤ) :
    ∃ f : P.obj (D.X i) ≅ A.obj (D.X i), P.map (e.f i) ≫ f.hom = (b i).hom ≫ A.map (e.f i) := by
  rcases lt_trichotomy i (-1) with hi|hi|hi
  · refine equivariantQuotientIso P A (e.f i) (b i) p a (𝟙 _) (b i) (by simp)
      ((D.isZero_of_isStrictlyGE (-1) i hi).eq_of_tgt _ _) ?_
    intro W u hu
    exact ⟨0, by simpa using hu.symm⟩
  · subst i
    refine equivariantQuotientIso P A (e.f (-1)) (b (-1)) p a (C.d (-2) (-1)) (b (-2))
      (hl (-2)) ?_ ?_
    · rw [← e.comm, (D.isZero_of_isStrictlyGE (-1) (-2)).eq_of_src (D.d (-2) (-1)) 0,
        comp_zero]
    · intro W u hu
      have : IsIso (HomologicalComplex.opcyclesMap e (-1)) :=
        isIso_opcyclesMap_of_quasiIsoAbove e (-1) (hgt _ (by decide)) (hgt _ (by decide))
      refine ⟨D.pOpcycles (-1) ≫ inv (HomologicalComplex.opcyclesMap e (-1)) ≫
        C.descOpcycles u (-2) (ComplexShape.prev_eq' _ (by rfl)) hu, ?_⟩
      rw [← Category.assoc, ← HomologicalComplex.p_opcyclesMap, Category.assoc,
        IsIso.hom_inv_id_assoc, HomologicalComplex.p_descOpcycles]
  · have := hgt i hi
    refine equivariantQuotientIso P A (e.f i) (b i) p a 0 (b i) (by simp) (by simp) ?_
    intro W u _
    exact ⟨inv (e.f i) ≫ u, by simp⟩

omit [P.Additive] [A.Additive] [Preadditive E] in
include hl in
/-- Intertwining with a degreewise epimorphism implies compatibility with the
target differential when the first functor preserves epimorphisms. -/
theorem truncatedProjectionIntertwines [∀ i, Epi (e.f i)] [P.PreservesEpimorphisms]
    (f : ∀ i, P.obj (D.X i) ≅ A.obj (D.X i))
    (hf : ∀ i, P.map (e.f i) ≫ (f i).hom = (b i).hom ≫ A.map (e.f i)) (i : ℤ) :
    P.map (D.d i (i+1)) ≫ (f (i+1)).hom = (f i).hom ≫ A.map (D.d i (i+1)) := by
  apply (cancel_epi (P.map (e.f i))).mp
  rw [← Category.assoc, ← P.map_comp, e.comm, P.map_comp, Category.assoc, hf,
    ← Category.assoc, hl, Category.assoc, ← A.map_comp, ← e.comm, A.map_comp,
    ← Category.assoc (P.map (e.f i)), hf, Category.assoc]

end HodgeAtoms
