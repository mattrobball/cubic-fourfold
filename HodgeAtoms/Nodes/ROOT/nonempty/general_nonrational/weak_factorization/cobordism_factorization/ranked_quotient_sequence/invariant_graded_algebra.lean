module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.graded_from_submodules
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.invariant_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.invariant_product

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)

universe u

namespace HodgeAtoms

/-- A morphism of modules factors through a monomorphism if each of its sections lies in the
image of the monomorphism. -/
private theorem exists_factor_of_mem_sections {Y : Scheme.{u}} {F N M : Y.Modules}
    (incl : N ⟶ M) [Mono incl] (h : F ⟶ M)
    (H : ∀ (W : Y.Opens) (x : Γ(F, W)), ∃ t : Γ(N, W), incl.app W t = h.app W x) :
    ∃ l : F ⟶ N, l ≫ incl = h := by
  have hz : h ≫ Limits.cokernel.π incl = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun W => ?_
    ext x
    obtain ⟨t, ht⟩ := H W x
    have h0 := congrArg (fun φ : N ⟶ Limits.cokernel incl => φ.app W t)
      (Limits.cokernel.condition incl)
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app] at h0 ⊢
    rw [ConcreteCategory.comp_apply, ← ht]
    exact h0
  exact ⟨Abelian.monoLift incl h hz, Abelian.monoLift_comp _ _ _⟩

/-- **The graded algebra of invariant sections.** Let `a, q : P → X` be maps with `π ∘ a = π ∘ q`,
for a quasi-compact quasi-separated `π : X → Y`, let `L` be an invertible sheaf on `X` and let
`ψ d` be isomorphisms between the two pullbacks of `L^⊗d` which respect the unit and the
multiplication of tensor powers. Then the invariant sections of the tensor powers form a
quasi-coherent graded algebra on `Y`. -/
theorem invariantGradedAlgebra_exists {P X Y : Scheme.{0}} {π : X ⟶ Y} {a q : P ⟶ X}
    [QuasiCompact π] [QuasiSeparated π] [QuasiCompact q] [QuasiSeparated q]
    (hπ : a ≫ π = q ≫ π) (L : InvertibleSheaf X)
    (ψ : ∀ d : ℕ, (pullback a).obj (TauCeti.tensorPow L.obj d) ≅
      (pullback q).obj (TauCeti.tensorPow L.obj d))
    (h1 : ((ψ 0).hom : (pullback a).obj (𝟙_ X.Modules) ⟶ (pullback q).obj (𝟙_ X.Modules)) ≫
        Functor.OplaxMonoidal.η (pullback q) = Functor.OplaxMonoidal.η (pullback a))
    (hmul : ∀ m n : ℕ,
      (pullback a).map (HilbertGraph.tensorMul L.obj m n) ≫ (ψ (m + n)).hom =
        Functor.OplaxMonoidal.δ (pullback a) (TauCeti.tensorPow L.obj m)
            (TauCeti.tensorPow L.obj n) ≫
          ((ψ m).hom ⊗ₘ (ψ n).hom) ≫
          inv (Functor.OplaxMonoidal.δ (pullback q) (TauCeti.tensorPow L.obj m)
            (TauCeti.tensorPow L.obj n)) ≫
          (pullback q).map (HilbertGraph.tensorMul L.obj m n)) :
    ∃ (A : QuasiCoherentGradedAlgebra Y)
      (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        (A.obj.gradedSectionsGrading W.1 d) →ₗ[Γ(Y, W.1)]
          Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1)),
      (∀ (W : Y.affineOpens) (d : ℕ), Function.Injective (sectionMap W d)) ∧
      (∀ {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
        (s : A.obj.gradedSectionsGrading W'.1 d),
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        sectionMap W d
          ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
            (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ =
          (TauCeti.tensorPow L.obj d).presheaf.map
            (homOfLE (Set.preimage_mono h : π ⁻¹ᵁ W.1 ≤ π ⁻¹ᵁ W'.1)).op
            (sectionMap W' d s)) ∧
      (∀ (W : Y.affineOpens) (d : ℕ)
        (s : Γ(TauCeti.tensorPow L.obj d, π ⁻¹ᵁ W.1)),
        s ∈ Set.range (sectionMap W d) ↔
          (ψ d).hom.app (q ⁻¹ᵁ (π ⁻¹ᵁ W.1))
              (a.pullbackSectionsLE (TauCeti.tensorPow L.obj d) (π ⁻¹ᵁ W.1)
                (q ⁻¹ᵁ (π ⁻¹ᵁ W.1))
                (le_of_eq (by
                  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ])) s) =
            q.pullbackSections (TauCeti.tensorPow L.obj d) (π ⁻¹ᵁ W.1) s) ∧
      (∀ W : Y.affineOpens,
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj 0, π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ = (1 : Γ(X, π ⁻¹ᵁ W.1))) ∧
      (∀ (W : Y.affineOpens) (m n : ℕ)
        (s : A.obj.gradedSectionsGrading W.1 m)
        (t : A.obj.gradedSectionsGrading W.1 n),
        letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj (n + m), π ⁻¹ᵁ W.1) :=
          Module.compHom _ (π.app W.1).hom
        sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
          (TauCeti.tensorPowAddIso L.obj m n).hom.app _
            (tmulRight (TauCeti.tensorPow L.obj m) (sectionMap W n t) (sectionMap W m s))) := by
  have hqc : ∀ d : ℕ, (TauCeti.tensorPow L.obj d).IsQuasicoherent :=
    fun d => HilbertGraph.tensorPow_isQuasicoherent L d
  choose N hN incl hmono hsec using fun d : ℕ =>
    invariantSections_exists hπ (TauCeti.tensorPow L.obj d) (ψ d)
  have : ∀ d : ℕ, (N d).IsQuasicoherent := hN
  have hone : ∃ oneN : 𝟙_ Y.Modules ⟶ N 0, oneN ≫ incl 0 =
      Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ≫
        (Scheme.Modules.pushforward π).map (𝟙 (𝟙_ X.Modules)) := by
    have := hmono 0
    refine exists_factor_of_mem_sections (incl 0) _ fun W x => ?_
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (hsec 0 W _).mpr (invariantSections_one hπ (ψ 0).hom h1 W x)
  obtain ⟨oneN, honeN⟩ := hone
  have hmulex : ∀ m n : ℕ, ∃ mulN : N m ⊗ N n ⟶ N (m + n),
      (incl m ⊗ₘ incl n) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
          (Scheme.Modules.pushforward π).map (HilbertGraph.tensorMul L.obj m n) =
        mulN ≫ incl (m + n) := by
    intro m n
    have := hmono (m + n)
    obtain ⟨l, hl⟩ := exists_factor_of_mem_sections (incl (m + n))
      ((incl m ⊗ₘ incl n) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
        (Scheme.Modules.pushforward π).map (HilbertGraph.tensorMul L.obj m n))
      (fun W x => (hsec (m + n) W _).mpr
        (invariantSections_mul hπ (incl m) (incl n) (HilbertGraph.tensorMul L.obj m n)
          (ψ m).hom (ψ n).hom (ψ (m + n)).hom (hmul m n)
          (fun W x => (hsec m W _).mp ⟨x, rfl⟩) (fun W x => (hsec n W _).mp ⟨x, rfl⟩) W x))
    exact ⟨l, hl.symm⟩
  choose mulN hmulN using hmulex
  obtain ⟨A, hA, S, hinj, hcomp, hres, hone', hmul'⟩ :=
    gradedAlgebraOfSubmodules π L N incl hmono oneN honeN mulN hmulN
  subst hA
  refine ⟨A, S, hinj, hres, ?_, hone', hmul'⟩
  intro W d s
  rw [← hsec d W.1 s]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨b, rfl⟩ := DirectSum.mem_summand.mp hx
    exact ⟨b, (hcomp W d b).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, hcomp W d t⟩

end HodgeAtoms
