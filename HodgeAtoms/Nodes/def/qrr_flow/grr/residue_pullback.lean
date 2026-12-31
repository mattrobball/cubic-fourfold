module

public import StacksFrontier.AlgebraicGeometry.AffineBaseChangeLocality.GlobalSectionsAffineCase
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- A map vanishing under the adjunction unit on the closed locus still
vanishes there after base change. -/
theorem qrrCoverResidue_unitZero {X N B Z : Scheme.{0}} (i : N ⟶ X) (k : B ⟶ X)
    (t : Z ⟶ N) (s : Z ⟶ B) (w : t ≫ i = s ≫ k)
    {E L : X.Modules} (φ : E ⟶ L)
    (h : φ ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L = 0) :
    (Scheme.Modules.pullback k).map φ ≫ (Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
      ((Scheme.Modules.pullback k).obj L) = 0 := by
  have hi : (Scheme.Modules.pullback i).map φ = 0 := by
    have e := congrArg (fun f => (Scheme.Modules.pullback i).map f ≫
      (Scheme.Modules.pullbackPushforwardAdjunction i).counit.app
        ((Scheme.Modules.pullback i).obj L)) h
    rw [Functor.map_comp, Category.assoc,
      (Scheme.Modules.pullbackPushforwardAdjunction i).left_triangle_components,
      Category.comp_id, Functor.map_zero, zero_comp] at e
    exact e
  let a := (Scheme.Modules.pullbackComp s k) ≪≫ (Scheme.Modules.pullbackCongr w.symm) ≪≫
    (Scheme.Modules.pullbackComp t i).symm
  have he : (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback k).map φ) = 0 := by
    apply (cancel_mono (a.hom.app L)).1
    rw [zero_comp]
    exact (a.hom.naturality φ).trans (by
      change a.hom.app E ≫ (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback i).map φ) = 0
      rw [hi, Functor.map_zero, comp_zero])
  refine ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.naturality ((Scheme.Modules.pullback k).map φ)).trans ?_
  change _ ≫ (Scheme.Modules.pushforward s).map
    ((Scheme.Modules.pullback s).map ((Scheme.Modules.pullback k).map φ)) = 0
  rw [he, Functor.map_zero, comp_zero]

/-- If a complex is exact, replacing its second arrow by a factor through
which it passes preserves exactness provided the new composite vanishes. -/
theorem qrrCoverResidue_exact {C : Type*} [Category C] [Abelian C]
    {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (u : B ⟶ E) (v : E ⟶ D)
    (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact) (e : u ≫ v = g)
    (z : f ≫ u = 0) : Epi (kernel.lift u f z) := by
  have hm : Mono (cokernel.desc f g w) :=
    (ShortComplex.exact_iff_mono_cokernel_desc _).mp h
  have hc : cokernel.desc f u z ≫ v = cokernel.desc f g w := by
    apply (cancel_epi (cokernel.π f)).1
    rw [cokernel.π_desc_assoc, cokernel.π_desc, e]
  have h' : (ShortComplex.mk f u z).Exact :=
    (ShortComplex.exact_iff_mono_cokernel_desc _).mpr (mono_of_mono_fac hc)
  exact h'.epi_kernelLift

/-- Base change of the node sequence surjects onto the kernel of restriction
to the inverse image of the nodes, including for a nonflat branch map. -/
theorem qrrCoverResidue_pullback {X N B Z : Scheme.{0}} (i : N ⟶ X)
    [IsAffineHom i] (k : B ⟶ X)
    (t : Z ⟶ N) (s : Z ⟶ B) (pb : IsPullback t s i k)
    {E L : X.Modules} [L.IsQuasicoherent] (φ : E ⟶ L)
    (h : φ ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L = 0)
    (hex : (ShortComplex.mk φ _ h).ShortExact) :
    ∃ e : (Scheme.Modules.pullback k).obj E ⟶
        kernel ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
          ((Scheme.Modules.pullback k).obj L)), Epi e := by
  let S := ShortComplex.mk φ _ h
  let F := Scheme.Modules.pullback k
  let T := S.map F
  have ht : T.Exact := hex.exact.map_of_epi_of_preservesCokernel F hex.epi_g inferInstance
  let M := (Scheme.Modules.pullback i).obj L
  let b := (Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans pb.w).app M
  have : IsIso b :=
    Stacks.AlgebraicGeometry.AffineBaseChangeLocality.isIso_baseChangeNatTrans pb M
  let adj := Scheme.Modules.pullbackPushforwardAdjunction s
  let y := T.g ≫ b
  let v := (Scheme.Modules.pushforward s).map ((adj.homEquiv _ _).symm y) ≫ inv b
  have e : adj.unit.app T.X₂ ≫ v = T.g := by
    have eq := (adj.homEquiv _ _).apply_symm_apply y
    rw [Adjunction.homEquiv_apply] at eq
    unfold v
    rw [← Category.assoc, eq]
    unfold y
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have z := qrrCoverResidue_unitZero i k t s pb.w φ h
  exact ⟨_, qrrCoverResidue_exact T.f T.g _ v T.zero ht e z⟩

end HodgeAtoms
