module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_splitting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.surjective_endomorphism
public section
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- An invariant quotient remains surjective on a section of the quotient by summands on which the symmetry minus identity is invertible. -/
theorem bigJFixed_invariantEpi {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (H : C ⥤ D) [H.Additive]
    {S : ShortComplex C} (b : S.Splitting)
    {J : Type*} [Fintype J] (V : J → C) (m : ∀ j, V j ⟶ S.X₁) (r : ∀ j, S.X₁ ⟶ V j)
    (hs : ∑ j, r j ≫ m j = 𝟙 _) (Φ : S.X₂ ⟶ S.X₂)
    (a : ∀ j, V j ⟶ V j) (ha : ∀ j, IsIso (a j - 𝟙 _))
    (hd : ∀ j, m j ≫ S.f ≫ Φ = a j ≫ m j ≫ S.f)
    {N : D} (d : H.obj S.X₂ ⟶ N) [Epi d] (h : H.map Φ ≫ d = d) :
    Epi (H.map b.s ≫ d) := by
  have kill (j : J) : H.map (m j) ≫ H.map S.f ≫ d = 0 := by
    rw [← cancel_epi (H.map (a j - 𝟙 _)), comp_zero, H.map_sub, H.map_id, sub_comp,
      Category.id_comp, sub_eq_zero]
    simp only [← Category.assoc, ← Functor.map_comp, ← hd]
    simp only [Functor.map_comp, Category.assoc, h]
  have hz : H.map S.f ≫ d = 0 := by
    calc
      _ = H.map (∑ j, r j ≫ m j) ≫ H.map S.f ≫ d := by rw [hs, H.map_id, Category.id_comp]
      _ = 0 := by simp only [Functor.map_sum, sum_comp, H.map_comp, Category.assoc,
        kill, comp_zero, Finset.sum_const_zero]
  have eq : H.map S.g ≫ H.map b.s ≫ d = d := by
    have hh := congrArg (fun k => H.map k ≫ d) b.id
    simpa only [Functor.map_add, H.map_comp, H.map_id, add_comp, Category.assoc, hz,
      comp_zero, zero_add, Category.id_comp] using hh
  exact epi_of_epi_fac eq

/-- The differential of a map fixed by an automorphism is invariant under its induced action on the restricted differentials. -/
theorem bigJFixed_invariantDifferential {X F : StackInGroupoids.{0}} {B : Scheme.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hB : IsDeligneMumford (schemeStack B))
    (p : StackInGroupoids.Hom X (schemeStack B)) (q : StackInGroupoids.Hom F (schemeStack B))
    (i : StackInGroupoids.Hom F X) (a : StackInGroupoids.Hom X X) (ha : i = i.vcomp a)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F.toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (i.vcomp p) (q.vcomp (Pseudofunctor.StrongTrans.id (schemeStack B).toSchPseudofunctor)))
    (d : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX p) ⟶ dmBaseDifferentials hF q)
    (hd : DmRelativeDifferentialOnSections hB hX hB hF p q i d)
    (D : (dmModulePullback a hX hX).obj (dmBaseDifferentials hX p) ⟶ dmBaseDifferentials hX p)
    (hD : DmRelativeDifferentialOnSections hB hX hB hX p p a D) :
    ((dmModulePullbackCongr hX hF ha).hom.app (dmBaseDifferentials hX p) ≫
        (dmModulePullbackComp i a hF hX hX).inv.app (dmBaseDifferentials hX p) ≫
        (dmModulePullback i hX hF).map D) ≫ d = d := by
  have h := dmRelativeDifferentialChainRule hB hB hB hF hX hX q p p i a hd hD
  have h' := dmRelativeDifferentialOnSections_congr hB hX hB hF p q ha h
  obtain ⟨_,_,hu⟩ := dmRelativeDifferentialOnSquare hB hX hB hF p q i _ c
  rw [Category.assoc, Category.assoc]
  exact (hu _ h').trans (hu _ hd).symm

/-- An invariant section giving a surjection from an isomorphic bundle gives a right inverse by finite type cancellation. -/
theorem bigJFixed_etaleSplit {Z : StackInGroupoids.{0}}
    (hZ : IsDeligneMumford Z) {M N P : DifferentialStackModules Z}
    (hq : SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M)
    (hf : M.IsFiniteType) (e : M ≅ N) (s : N ⟶ P) (d : P ⟶ M) [Epi (s ≫ d)] :
    ∃ l : M ⟶ P, l ≫ d = 𝟙 _ ∧ ∀ t : P ⟶ P, s ≫ t = s → l ≫ t = l := by
  have := isIso_of_epi_finiteType_of_isDeligneMumford hZ M hq hf (e.hom ≫ s ≫ d)
  refine ⟨inv (e.hom ≫ s ≫ d) ≫ e.hom ≫ s, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, IsIso.inv_hom_id]
  · intro t ht
    rw [Category.assoc, Category.assoc, ht]

end HodgeAtoms
