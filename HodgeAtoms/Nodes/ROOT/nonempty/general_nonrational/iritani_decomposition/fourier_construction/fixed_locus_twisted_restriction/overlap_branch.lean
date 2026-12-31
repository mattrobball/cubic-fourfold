module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vector_map

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

local notation "sp(" l ")" => Spec.map (CommRingCat.ofHom l)

/-- Transport the coordinate expression of a branch vector along a
semilinear map of cotangent modules and a compatible map of families. -/
theorem bigJFixed_overlap_branch {R S : CommRingCat.{0}} {B L M : Type} [CommRing B]
    [AddCommGroup L] [Module R L] [Module (MulOpposite R) L] [IsCentralScalar R L]
    [AddCommGroup M] [Module S M] [Module (MulOpposite S) M] [IsCentralScalar S M]
    (f : R ⟶ S) (g : L → M) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ r x, g (r • x) = f r • g x)
    {X X' Z Z' : Schemeᵒᵖ ⥤ Type} (i : X ⟶ Z) (j : X' ⟶ Z') (p : X' ⟶ X) (q : Z' ⟶ Z)
    (hcomm : j ≫ q = p ≫ i)
    (u : X.obj (op (Spec (.of (TrivSqZeroExt R L)))))
    (v : X'.obj (op (Spec (.of (TrivSqZeroExt S M)))))
    (hu : ∀ F : TrivSqZeroExt R L →+* TrivSqZeroExt S M,
      (∀ r, F (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
      (∀ x, (F (TrivSqZeroExt.inr x)).fst = 0) →
      (∀ x, g x = (F (TrivSqZeroExt.inr x)).snd) →
      p.app _ v = X.map sp(F).op u)
    (A : yoneda.obj (Spec (.of B)) ⟶ Z) (ρ : B →+* TrivSqZeroExt R L)
    (hρ : A.app _ sp(ρ) = i.app _ u) :
    ∃ τ : B →+* TrivSqZeroExt S M, (∀ x, (τ x).fst = f (ρ x).fst) ∧
      (∀ x, (τ x).snd = g (ρ x).snd) ∧ A.app _ sp(τ) = q.app _ (j.app _ v) := by
  obtain ⟨F,hf,hs,hl,hr⟩ := bigJFixed_vector_map f.hom g hadd hsmul
  have H := hu F hl (fun x => by rw [hr]; rfl) (fun x => by rw [hr]; rfl)
  refine ⟨F.comp ρ,fun x => hf _,fun x => hs _,?_⟩
  change A.app _ (Spec.map (CommRingCat.ofHom ρ ≫ CommRingCat.ofHom F)) = _
  rw [Spec.map_comp]
  change A.app _ ((yoneda.obj _).map sp(F).op sp(ρ)) = _
  refine (A.naturality_apply sp(F).op sp(ρ)).trans ?_
  refine (congrArg (Z.map sp(F).op) hρ).trans ?_
  refine (i.naturality_apply sp(F).op u).symm.trans ?_
  exact (congrArg (i.app _) H.symm).trans (congrArg (fun t => t.app _ v) hcomm.symm)
end HodgeAtoms
