module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_cut_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_comb
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.iterate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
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
/-- **Source comparison from the selected summand of a comb, with an
operator on the absolute complex.** The same as the source comparison from
the selected summand of a comb, where the raw operator on the absolute
complex is replaced by any operator that is compatible with the repeated
squares of the differences on the dual sections and on the domain term and
has the fixed summand as its character retract. -/
theorem Stack.bigJFixed_source_apply_op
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
    -- the trivial character
    (s : ∀ X : D[B.X], X ⟶ X) (hs : ∀ {X Y : D[B.X]} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    (hone : ∀ X : D[B.X], s X = 𝟙 X)
    -- the domain presentation, its comb and the comparison maps
    {G Pt Xc Ua X : D[B.X]} {n : ℕ} (Pi Yi : Fin n → D[B.X])
    (Ti : ∀ i, Retract (Yi i) (Pi i))
    (ψ : complexDual U ⟶ G) (tG : G ⟶ Pt) (d : Pt ⟶ ⨁ Pi)
    (J : ⨁ Pi ≅ Tr.pullback⟦(1 : ℤ)⟧)
    (C : G ⟶ P₀.cotangentObject hB.1 hD.1)
    (pG : Xc ⟶ G) (mG : Pt ⟶ Xc⟦(1 : ℤ)⟧)
    {pc : Xc ⟶ P₀.cotangentObject hB.1 hD.1} {dc : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Xc⟦(1 : ℤ)⟧}
    (lower : Triangle.mk pc Tr.transitivity dc ∈ distTriang _)
    (hpC : pG ≫ C = pc) (hCt : C ≫ Tr.transitivity = tG ≫ d ≫ J.hom)
    (hdm : (d ≫ J.hom) ≫ dc = mG)
    -- the absolute triangle of the glued family
    {aa : Ua ⟶ complexDual U} {ca : Pt ⟶ Ua⟦(1 : ℤ)⟧}
    (abs : Triangle.mk aa (ψ ≫ tG) ca ∈ distTriang _)
    -- raw operators
    (xU : U ⟶ U) (u : Pt ⟶ Pt) (tP : ⨁ Pi ⟶ ⨁ Pi)
    (hxU : complexDualMap xU ≫ ψ ≫ tG = (ψ ≫ tG) ≫ u)
    (hut : u ≫ d = d ≫ tP)
    -- the fixed summands
    (Pa : Retract (DerivedCategory.Q.obj F.resolution) Ua)
    (hPf : bigJFixed_spectral_retract (xU - s U) Pf)
    (kc : ℕ) {L : List D[B.X]} (Pt' : Retract X Pt)
    (hp : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[kc] (u - s Pt)) Pt')
    -- the operator on the absolute complex
    (ua : Ua ⟶ Ua)
    (hua : ua ≫ aa = aa ≫ (fun v : complexDual U ⟶ complexDual U => v ≫ v)^[L.length + kc]
      (complexDualMap xU - complexDualMap (s U)))
    (hsa : (fun v : Pt ⟶ Pt => v ≫ v)^[L.length + kc] (u - s Pt) ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧')
    (hPa : bigJFixed_spectral_retract ua Pa)
    (M : Retract (⨁ Yi) (⨁ Pi)) (hMr : M.r = biproduct.map fun i => (Ti i).r)
    (hm : bigJFixed_spectral_retract
      ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[L.length + kc] (tP - s (⨁ Pi))) M)
    (path : BigJAssembly.TrianglePath L (Pt'.i ≫ d ≫ M.r)) (hL : ∀ A ∈ L, IsZero A)
    (hfac : ∀ i, ∃ f : Yi i ⟶ Xc⟦(1 : ℤ)⟧, (Ti i).r ≫ f = biproduct.ι Pi i ≫ J.hom ≫ dc)
    (j : (⨁ Yi) ⊞ (pull(g,hP.1,hB.1)).obj M' ≅ ⨁ Pi)
    (hjl : biprod.inl ≫ j.hom = biproduct.map fun i => (Ti i).i)
    -- the absolute comparison map
    (φa : Ua ⟶ Xc) (hφ : Pa.r ≫ Pa.i ≫ φa = φa)
    (hap : aa ≫ ψ = φa ≫ pG) (hcm : ca ≫ φa⟦(1 : ℤ)⟧' = mG)
    (h₀ : IsIso ((homologyFunctor _ 0).map (Pa.i ≫ φa)))
    (h₁ : Epi ((homologyFunctor _ (-1)).map (Pa.i ≫ φa)))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj F.resolution))) :
    BigJAssembly.SourceNormalization hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf (ψ ≫ C) := by
  obtain ⟨Rd, ta, -, -, -, hra, hRs, hRd, hfix, hdc, hj⟩ := bigJFixed_source_comb s hs Pi Yi Ti
    d J dc u tP hut kc Pt' hp M hMr hm path hL hfac j hjl
  have b2 : (complexDualMap xU - complexDualMap (s U)) ≫ ψ ≫ tG = (ψ ≫ tG) ≫ (u - s Pt) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, hxU, hone, hone, complexDualMap_id,
      Category.id_comp, Category.comp_id]
  exact Stack.bigJFixed_source_cut_dual hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf hq
    p hf F HE Tr e₀ comp ψ tG (d ≫ J.hom) C pG mG lower hpC hCt hdm xU (s U) hPf
    (L.length + kc) abs ua _ ta hua
    (bigJFixed_iterate_square_comm b2 (L.length + kc)) hsa hra Pa Pt' Rd
    hPa hRs hRd hfix φa hφ hap hcm h₀ h₁ hz hdc
    (j ≪≫ J) hj

end HodgeAtoms
