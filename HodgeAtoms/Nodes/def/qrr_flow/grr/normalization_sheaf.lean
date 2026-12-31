module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.normalization_sections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula

public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped SheafOfModules

namespace HodgeAtoms
universe u v w r t

/-- Check exactness using any section models for the three terms on
a covering class. Only the last identification needs to preserve zero. -/
theorem qrrFlowGRRChartExact {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
    [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{t})]
    (S : ShortComplex (SheafOfModules.{t} R)) (B : C → Prop)
    (cover : ∀ (U : C) (T : Sieve U), (∀ ⦃V : C⦄ (f : V ⟶ U), B V → T f) → T ∈ J U)
    (charts : ∀ V, B V →
      ∃ (A D : Type w) (N : Type w) (_ : AddCommGroup N)
        (p : S.X₁.val.obj (op V) ≃ A)
        (q : S.X₂.val.obj (op V) ≃ D)
        (n : S.X₃.val.obj (op V) ≃+ N) (f : A → D) (g : D → N),
      (∀ x, q (S.f.val.app (op V) x) = f (p x)) ∧
      (∀ y, n (S.g.val.app (op V) y) = g (q y)) ∧
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g) :
    S.ShortExact := by
  have localExact (V : C) (hV : B V) :
      Function.Injective (S.f.val.app (op V)) ∧
      Function.Exact (S.f.val.app (op V)) (S.g.val.app (op V)) ∧
      Function.Surjective (S.g.val.app (op V)) := by
    obtain ⟨A,D,N,hN,p,q,n,f,g,hf,hg,inj,ex,sur⟩ := charts V hV
    refine ⟨fun x y hxy => p.injective (inj ?_), ?_, ?_⟩
    · exact (hf x).symm.trans ((congrArg q hxy).trans (hf y))
    · intro y
      rw [← n.injective.eq_iff, map_zero, hg]
      refine (ex (q y)).trans ?_
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨z, rfl⟩ := p.surjective x
        exact ⟨z, q.injective ((hf z).trans hx)⟩
      · rintro ⟨z, rfl⟩
        exact ⟨p z, (hf z).symm⟩
    · intro z
      obtain ⟨x,hx⟩ := sur (n z)
      obtain ⟨y,rfl⟩ := q.surjective x
      exact ⟨y, n.injective ((hg y).trans hx)⟩
  refine ShortComplex.ShortExact.mk' ?_
    (Stacks.SheafOfModules.mono_of_injective_on_covering_objects B cover S.f
      (fun V hV => (localExact V hV).1))
    (Stacks.SheafOfModules.epi_of_surjective_on_covering_objects B cover S.g
      (fun V hV => (localExact V hV).2.2))
  rw [ShortComplex.exact_iff_epi_toCycles]
  apply Stacks.SheafOfModules.epi_of_surjective_on_covering_objects B cover
  intro V hV z
  have hzero : S.g.val.app (op V) (S.iCycles.val.app (op V) z) = 0 := by
    change (S.iCycles ≫ S.g).val.app (op V) z = 0
    rw [S.iCycles_g]
    rfl
  obtain ⟨y,hy⟩ := ((localExact V hV).2.1 _).mp hzero
  have : Mono ((SheafOfModules.forget R).map S.iCycles) := inferInstance
  have hm : Mono (((SheafOfModules.forget R).map S.iCycles).app (op V)) := inferInstance
  refine ⟨y, (ModuleCat.mono_iff_injective _).mp hm ?_⟩
  change (S.toCycles ≫ S.iCycles).val.app (op V) y = S.iCycles.val.app (op V) z
  rw [S.toCycles_i, hy]

/-- A complex of modules on a ringed site is short exact if, on a covering
class of charts, its maps are restriction and branch difference for closed
gluing squares of schemes. No surjectivity on arbitrary opens is required. -/
theorem qrrFlowGRRNormalizationSheaf {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
    [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{t})]
    (S : ShortComplex (SheafOfModules.{t} R)) (B : C → Prop)
    (cover : ∀ (U : C) (T : Sieve U), (∀ ⦃V : C⦄ (f : V ⟶ U), B V → T f) → T ∈ J U)
    (charts : ∀ V, B V →
      ∃ (X Y Z P : Scheme.{w}) (i : Z ⟶ X) (j : Z ⟶ Y) (a : X ⟶ P) (b : Y ⟶ P)
        (_ : IsClosedImmersion i) (_ : IsClosedImmersion j) (_ : IsAffineHom a)
        (_ : IsAffineHom b) (h : IsPushout i j a b) (U : P.Opens) (_ : IsAffineOpen U)
        (p : S.X₁.val.obj (op V) ≃ Γ(P, U))
        (q : S.X₂.val.obj (op V) ≃ Γ(Y, b ⁻¹ᵁ U) × Γ(X, a ⁻¹ᵁ U))
        (n : S.X₃.val.obj (op V) ≃+ Γ(Z, j ⁻¹ᵁ (b ⁻¹ᵁ U))),
      let e : i ⁻¹ᵁ (a ⁻¹ᵁ U) = j ⁻¹ᵁ (b ⁻¹ᵁ U) :=
        congrArg (fun f : Z ⟶ P => f ⁻¹ᵁ U) h.w
      let left := i.app (a ⁻¹ᵁ U) ≫ eqToHom (congrArg (fun W => Γ(Z, W)) e)
      (∀ x, q (S.f.val.app (op V) x) = ((b.app U).hom (p x), (a.app U).hom (p x))) ∧
      (∀ y, n (S.g.val.app (op V) y) = (j.app (b ⁻¹ᵁ U)).hom (q y).1 - left.hom (q y).2)) :
    S.ShortExact := by
  apply qrrFlowGRRChartExact.{u,v,w,r,t} S B cover
  intro V hV
  obtain ⟨X,Y,Z,P,i,j,a,b,hi,hj,ha,hb,h,U,hU,p,q,n,hf,hg⟩ := charts V hV
  obtain ⟨inj,ex,sur⟩ := qrrFlowGRRNormalizationSections h U hU
  exact ⟨_, _, _, _, p, q, n, _, _, hf, hg, inj, ex, sur⟩

end HodgeAtoms
