module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arms_norm
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
/-- Derived pullback along a map of Deligne–Mumford stacks. -/
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
/-- The source comparison on the ordered open part, with a specified
fixed summand of sections and a specified relative obstruction arrow. -/
structure BigJAssembly.SourceNormalization
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (g : StackInGroupoids.Hom B.X P.X)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    (m₁ m₀ : ℕ) (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
    (M' : D[P.X]) {Y₀ U : D[B.X]} (Pf : Retract Y₀ U)
    (ψ : complexDual U ⟶ P₀.cotangentObject hB.1 hD.1) : Prop where
  out : ∃ (hq : q.left = g.vcomp k.left) (Gf : D[B.X]) (Θ : Gf ≅ complexDual Y₀)
    (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
    (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
    (HE : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
    (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
      q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
    (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (comp : F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀)
    -- the fixed part of the relative theory is dual to the fixed part of the sections
    (Lr : Retract Gf (complexDual U)) (hLr : Θ.inv ≫ Lr.i ≫ ψ = complexDualMap Pf.r ≫ ψ)
    (wm : (pull(g,hP.1,hB.1)).obj M' ⟶ P₀.cotangentObject hB.1 hD.1)
    -- SOURCE 1 the absolute triangle of the glued family and the cut of the domain term
    (Ua Sd Kc Dn Xc : D[B.X])
    (aa : Ua ⟶ complexDual U) (ba : complexDual U ⟶ Sd) (ca : Sd ⟶ Ua⟦(1 : ℤ)⟧)
    (ln : Kc ⟶ Sd) (rn : Sd ⟶ Tr.pullback⟦(1 : ℤ)⟧) (dn : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Kc⟦(1 : ℤ)⟧)
    (abs : Triangle.mk aa ba ca ∈ distTriang _)
    (cut : Triangle.mk ln rn dn ∈ distTriang _)
    -- SOURCE 2 the fixed retracts; the relative one is dual to the retract of the sections
    (Pa : Retract (DerivedCategory.Q.obj F.resolution) Ua)
    (Rd : Retract Dn (Tr.pullback⟦(1 : ℤ)⟧))
    -- SOURCE 3 one operator on every term, zero exactly on the fixed parts
    (ua : Ua ⟶ Ua) (va : complexDual U ⟶ complexDual U) (sa : Sd ⟶ Sd) (ka : Kc ⟶ Kc)
    (ta : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Tr.pullback⟦(1 : ℤ)⟧)
    (hua : ua ≫ aa = aa ≫ va) (hva : va ≫ ba = ba ≫ sa) (hsa : sa ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧')
    (hka : ka ≫ ln = ln ≫ sa) (hra : sa ≫ rn = rn ≫ ta) (hda : ta ≫ dn = dn ≫ ka⟦(1 : ℤ)⟧')
    (hu : Pa.i ≫ ua = 0) (hu' : ua ≫ Pa.r = 0) (iu : IsIso (ua + Pa.r ≫ Pa.i))
    (hv : Lr.i ≫ va = 0) (hv' : va ≫ Lr.r = 0) (iv : IsIso (va + Lr.r ≫ Lr.i))
    (ht : Rd.i ≫ ta = 0) (ht' : ta ≫ Rd.r = 0) (it : IsIso (ta + Rd.r ≫ Rd.i))
    (moving : IsIso ka)
    -- SOURCE 4 the cut domain term is its fixed part plus the pulled back rest
    (j₀ : Dn ⊞ (pull(g,hP.1,hB.1)).obj M' ≅ Tr.pullback⟦(1 : ℤ)⟧)
    (hinl : biprod.inl ≫ j₀.hom = Rd.i)
    -- SOURCE 5 the cotangent triangle of the open part and the comparison maps
    (pc : Xc ⟶ P₀.cotangentObject hB.1 hD.1) (dc : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Xc⟦(1 : ℤ)⟧)
    (lower : Triangle.mk pc Tr.transitivity dc ∈ distTriang _)
    (φa : Ua ⟶ Xc) (hφ : Pa.r ≫ Pa.i ≫ φa = φa)
    (haψ : aa ≫ ψ = φa ≫ pc) (hψq : ψ ≫ Tr.transitivity = ba ≫ rn)
    (hrd : rn ≫ dc = ca ≫ φa⟦(1 : ℤ)⟧')
    (h₀ : IsIso ((homologyFunctor _ 0).map (Pa.i ≫ φa)))
    (h₁ : Epi ((homologyFunctor _ (-1)).map (Pa.i ≫ φa)))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj F.resolution))),
    wm ≫ Tr.transitivity = biprod.inr ≫ j₀.hom

end HodgeAtoms
