module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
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
/-- **Source comparison from a cut domain presentation, with the dual
fixed part.** The same as the source comparison from a cut domain
presentation, where the fixed part of the relative theory is the dual of
the fixed summand of the sections, and its operator is the dual
difference operator after any number of squarings. -/
theorem Stack.bigJFixed_source_cut_dual
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (g : StackInGroupoids.Hom B.X P.X)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    (m₁ m₀ : ℕ) (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
    (M' : D[P.X]) {Y₀ U : D[B.X]} (Pf : Retract Y₀ U)
    (hq : q.left = g.vcomp k.left)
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
    -- the difference operator on the sections, with its fixed summand
    (dU aU : U ⟶ U) (hPf : bigJFixed_spectral_retract (dU - aU) Pf) (kv : ℕ)
    -- the absolute triangle of the glued family
    {aa : Ua ⟶ complexDual U} {ca : Pt ⟶ Ua⟦(1 : ℤ)⟧}
    (abs : Triangle.mk aa (ψ ≫ tG) ca ∈ distTriang _)
    -- one operator on every term, zero exactly on the fixed parts
    (ua : Ua ⟶ Ua) (sa : Pt ⟶ Pt)
    (ta : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Tr.pullback⟦(1 : ℤ)⟧)
    (hua : ua ≫ aa = aa ≫ (fun v : complexDual U ⟶ complexDual U => v ≫ v)^[kv]
      (complexDualMap dU - complexDualMap aU))
    (hva : (fun v : complexDual U ⟶ complexDual U => v ≫ v)^[kv]
      (complexDualMap dU - complexDualMap aU) ≫ ψ ≫ tG = (ψ ≫ tG) ≫ sa)
    (hsa : sa ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧') (hra : sa ≫ rn = rn ≫ ta)
    (Pa : Retract (DerivedCategory.Q.obj F.resolution) Ua) (Rs : Retract Xs Pt)
    (Rd : Retract Dn (Tr.pullback⟦(1 : ℤ)⟧))
    (hPa : bigJFixed_spectral_retract ua Pa)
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
  obtain ⟨R, hRi, -, hR⟩ := bigJFixed_spectral_dual dU aU Pf hPf
  exact Stack.bigJFixed_source_cut hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf hq
    (Iso.refl _) p hf F HE Tr e₀ comp ψ tG rn C pG mG lower hpC hCt hdm R
    (by rw [hRi, Iso.refl_inv, Category.id_comp]) abs ua _ sa ta hua hva hsa hra Pa Rs Rd hPa
    (bigJFixed_spectral_iterate hR kv) hRs hRd hfix φa hφ hap hcm h₀ h₁ hz hdc j hj

end HodgeAtoms
