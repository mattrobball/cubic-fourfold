module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_exchange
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
/-- **Source comparison from a cut domain presentation.** The absolute
triangle of the glued family ends at a domain presentation that maps to
the shifted pulled back cotangent term by an equivariant arrow, invertible
between the fixed summands. Then the cone of that arrow is moving, the
moving complement of the cotangent term lifts, and the source comparison
on the ordered open part holds for the obstruction arrow through the
presentation. -/
theorem Stack.bigJFixed_source_cut
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (g : StackInGroupoids.Hom B.X P.X)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    (m₁ m₀ : ℕ) (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
    (M' : D[P.X]) {Y₀ U : D[B.X]} (Pf : Retract Y₀ U)
    (hq : q.left = g.vcomp k.left) {Gf : D[B.X]} (Θ : Gf ≅ complexDual Y₀)
    (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
    (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
    (HE : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
    (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
      q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
    (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (comp : F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀)
    -- the domain presentation, its arrow to the cotangent term and the comparison maps
    {G Pt Xc Ua Xs Dn : D[B.X]}
    (ψ : complexDual U ⟶ G) (tG : G ⟶ Pt) (rn : Pt ⟶ Tr.pullback⟦(1 : ℤ)⟧)
    (C : G ⟶ P₀.cotangentObject hB.1 hD.1)
    (pG : Xc ⟶ G) (mG : Pt ⟶ Xc⟦(1 : ℤ)⟧)
    {pc : Xc ⟶ P₀.cotangentObject hB.1 hD.1} {dc : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Xc⟦(1 : ℤ)⟧}
    (lower : Triangle.mk pc Tr.transitivity dc ∈ distTriang _)
    (hpC : pG ≫ C = pc) (hCt : C ≫ Tr.transitivity = tG ≫ rn) (hdm : rn ≫ dc = mG)
    -- the fixed part of the relative theory
    (Lr : Retract Gf (complexDual U))
    (hLr : Θ.inv ≫ Lr.i ≫ ψ ≫ C = complexDualMap Pf.r ≫ ψ ≫ C)
    -- the absolute triangle of the glued family
    {aa : Ua ⟶ complexDual U} {ca : Pt ⟶ Ua⟦(1 : ℤ)⟧}
    (abs : Triangle.mk aa (ψ ≫ tG) ca ∈ distTriang _)
    -- one operator on every term, zero exactly on the fixed parts
    (ua : Ua ⟶ Ua) (va : complexDual U ⟶ complexDual U) (sa : Pt ⟶ Pt)
    (ta : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Tr.pullback⟦(1 : ℤ)⟧)
    (hua : ua ≫ aa = aa ≫ va) (hva : va ≫ ψ ≫ tG = (ψ ≫ tG) ≫ sa)
    (hsa : sa ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧') (hra : sa ≫ rn = rn ≫ ta)
    (Pa : Retract (DerivedCategory.Q.obj F.resolution) Ua) (Rs : Retract Xs Pt)
    (Rd : Retract Dn (Tr.pullback⟦(1 : ℤ)⟧))
    (hPa : bigJFixed_spectral_retract ua Pa) (hLv : bigJFixed_spectral_retract va Lr)
    (hRs : bigJFixed_spectral_retract sa Rs) (hRd : bigJFixed_spectral_retract ta Rd)
    (hfix : IsIso (Rs.i ≫ rn ≫ Rd.r))
    -- the absolute comparison map
    (φa : Ua ⟶ Xc) (hφ : Pa.r ≫ Pa.i ≫ φa = φa)
    (hap : aa ≫ ψ = φa ≫ pG) (hcm : ca ≫ φa⟦(1 : ℤ)⟧' = mG)
    (h₀ : IsIso ((homologyFunctor _ 0).map (Pa.i ≫ φa)))
    (h₁ : Epi ((homologyFunctor _ (-1)).map (Pa.i ≫ φa)))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj F.resolution)))
    -- the boundary is invariant, and the fixed part plus the pulled back rest
    (hdc : ta ≫ dc = 0)
    (j : Dn ⊞ (pull(g,hP.1,hB.1)).obj M' ≅ Tr.pullback⟦(1 : ℤ)⟧)
    (hj : IsIso (biprod.inl ≫ j.hom ≫ Rd.r)) :
    BigJAssembly.SourceNormalization hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf (ψ ≫ C) := by
  obtain ⟨hu, hu', iu⟩ := (bigJFixed_spectral_retract_iff _ _).1 hPa
  obtain ⟨hv, hv', iv⟩ := (bigJFixed_spectral_retract_iff _ _).1 hLv
  obtain ⟨ht, ht', it⟩ := (bigJFixed_spectral_retract_iff _ _).1 hRd
  obtain ⟨Kc, ln, dn, ka, cut, hka, hda, moving⟩ :=
    bigJFixed_moving_cut rn sa ta hra Rs Rd hRs hRd hfix
  obtain ⟨j₀, wm, hinl, -, hw⟩ := bigJFixed_moving_lift Rd j hj lower ta ht' it hdc
  have haψ : aa ≫ ψ ≫ C = φa ≫ pc := by
    rw [← hpC, ← Category.assoc, hap, Category.assoc]
  have hψq : (ψ ≫ C) ≫ Tr.transitivity = (ψ ≫ tG) ≫ rn := by
    rw [Category.assoc, hCt, Category.assoc]
  have hrd : rn ≫ dc = ca ≫ φa⟦(1 : ℤ)⟧' := by
    rw [hdm, hcm]
  exact ⟨⟨hq, Gf, Θ, p, hf, F, HE, Tr, e₀, comp, Lr, hLr, wm, Ua, Pt, Kc, Dn, Xc, aa, ψ ≫ tG,
    ca, ln, rn, dn, abs, cut, Pa, Rd, ua, va, sa, ka, ta, hua, hva, hsa, hka, hra, hda, hu, hu',
    iu, hv, hv', iv, ht, ht', it, moving, j₀, hinl, pc, dc, lower, φa, hφ, haψ, hψq, hrd, h₀, h₁,
    hz, hw⟩⟩

end HodgeAtoms
