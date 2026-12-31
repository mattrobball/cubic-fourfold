module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.extend

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A lift from the essential image can be replaced by a lift from the
strict image by first transporting along the inverse base isomorphism. -/
theorem chart_lift_of_essImage {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (p : B ⥤ C) (I : A ⥤ B)
    (hI : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ p))
    {y b : B} {V U : C} (f : V ⟶ U) (m : y ⟶ b) (hm : p.IsHomLift f m)
    (hy : I.essImage y) : ∃ (a : A) (n : I.obj a ⟶ b), p.IsHomLift f n := by
  obtain ⟨a, ⟨e⟩⟩ := hy
  obtain ⟨z, g, hg⟩ := hI.exists_lift (p.map e.inv) a rfl
  have he : p.map (I.map g) = _ := IsHomLift.fac' (I ⋙ p) (p.map e.inv) g
  refine ⟨z, I.map g ≫ e.hom ≫ m, IsHomLift.of_fac' p _ _
    ((IsHomLift.domain_eq (I ⋙ p) (p.map e.inv) g).trans (IsHomLift.domain_eq p f m))
    (IsHomLift.codomain_eq p f m) ?_⟩
  rw [p.map_comp, he, p.map_comp, IsHomLift.fac' p f m]
  simp

/-- A chart containing the split torsors covers the entire action quotient
for the fppf topology, via the torsor of each given object. -/
theorem markedChart_cover {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {B D : Type*} [Category* B] [Category* D] (p : B ⥤ Over S)
    (hp : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p)
    (L : B ⥤ StackActionQuotientTotal G A) (hL : L ⋙ stackActionQuotientProjection G A = p)
    (I : D ⥤ B) (hI : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (I ⋙ p))
    (split : ∀ t, (∃ s : (L.obj t).base.base ⟶ ((torsorTotalSpace G).obj (L.obj t).base).X,
      s ≫ (L.obj t).base.fiber.π = 𝟙 _) → I.essImage t)
    (U : Over S) (b : p.Fiber U) :
    ∃ R ∈ (Scheme.fppfTopology.over S) U, ∀ ⦃V : Over S⦄ ⦃f : V ⟶ U⦄, R f →
      ∃ (a : D) (m : I.obj a ⟶ b.val), p.IsHomLift f m := by
  subst p
  rcases b with ⟨b, rfl⟩
  let p := L ⋙ stackActionQuotientProjection G A
  obtain ⟨E, π, hf, hl, hs, ht⟩ := exists_trivializing_cover G X A (L.obj b)
  refine ⟨Sieve.generate (.singleton π), ?_, ?_⟩
  · rw [← Presieve.ofArrows_pUnit.{0}, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_ofArrows]
    refine Precoverage.generate_mem_toGrothendieck ?_
    rw [Presieve.ofArrows_pUnit]
    exact π.left.singleton_mem_fppfPrecoverage
  intro V f h
  obtain ⟨y, m, hm⟩ := hp.exists_lift f b rfl
  refine chart_lift_of_essImage p I hI f m hm (split y ?_)
  rcases h with ⟨W, g, k, hk, rfl⟩
  cases hk
  obtain ⟨e⟩ := ht (L.obj y) (L.map m) (eqToHom (IsHomLift.domain_eq p (g ≫ π) m) ≫ g) (by
    change _ = p.map m
    rw [IsHomLift.fac' p (g ≫ π) m]
    simp)
  exact torsor_exists_section G e.hom ((trivialTorsorPointedFamily G).sec _)
    ((trivialTorsorPointedFamily G).sec_π _)
end HodgeAtoms.Stack
