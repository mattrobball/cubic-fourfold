module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_apply_op
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_select
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_factor
import StacksFrontier.Homology.DerivedCategory.HomFromSingleNonzero
public section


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
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- **Source comparison from a based chain, with an operator on the
absolute complex.** The same as the source comparison from a based chain,
where the raw operator on the absolute complex is replaced by any operator
that is compatible with the repeated squares of the differences on the dual
sections and on the partial sum and has the fixed summand as its character
retract. -/
theorem Stack.bigJFixed_based_source_op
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
    -- the chain on the source
    {n : ℕ} {I : Type*} {Xc G Pt : D[B.X]} (src : Prop)
    (Bi Pi Gi : Fin (n + 1) → D[B.X]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (ψi : ∀ i, complexDual (Bi i) ⟶ Gi i) (pi : ∀ i, Xc ⟶ Gi i)
    (mi : ∀ i, Pi i ⟶ (shiftFunctor D[B.X] (1 : ℤ)).obj Xc)
    (pG : Xc ⟶ G) (tG : G ⟶ Pt) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (sI : I → ∀ X : D[B.X], X ⟶ X) (Lc : Fin n → I → D[B.X]) (res : ∀ i, U ⟶ Bi i)
    (chain : bigJFixed_based_chain src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res) (hsrc : src)
    -- the trivial character
    (ι₀ : I) (hs : ∀ {X Y : D[B.X]} (f : X ⟶ Y), sI ι₀ X ≫ f = f ≫ sI ι₀ Y)
    (hone : ∀ X : D[B.X], sI ι₀ X = 𝟙 X)
    -- the triangle of the partial total object and the lower triangles
    {mG : Pt ⟶ Xc⟦(1 : ℤ)⟧} (hm : Triangle.mk pG tG mG ∈ distTriang _)
    {pc : Xc ⟶ P₀.cotangentObject hB.1 hD.1} {dc : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Xc⟦(1 : ℤ)⟧}
    (lower : Triangle.mk pc Tr.transitivity dc ∈ distTriang _)
    (c₀ : Gi 0 ⟶ P₀.cotangentObject hB.1 hD.1) (hc₀ : pi 0 ≫ c₀ = pc)
    {v : P₀.cotangentObject hB.1 hD.1 ⟶ ⨁ fun j : Fin n => Pi j.succ}
    (hv : Triangle.mk c₀ v ((biproduct.desc fun j : Fin n => mi j.succ) ≫ (pi 0)⟦(1 : ℤ)⟧') ∈
      distTriang _)
    -- the weights of the comb
    (hQ : IsDeligneMumford B.X)
    {ι : Type*} (r : ι → D[B.X] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules B.X, Vec[B.X] A →
      (∀ x, r x ((shiftFunctor D[B.X] (1 : ℤ)).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules B.X) 0).obj A)) = 0) → IsZero A)
    (tri : ∀ i, Triangle.mk (pi i) (τ i) (mi i) ∈ distTriang D[B.X])
    (u : Pt ⟶ Pt) (hu : tG ≫ u = l ≫ tG)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hvm : ∀ i, vi i ≫ mi i = mi i)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules B.X) 0).map (τ i)))
    (hPt : PerfectAmplitudeComplex B.X hQ Pt) (hY : PerfectAmplitudeComplex B.X hQ (⨁ Pi))
    (hl : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, ∃ M : DifferentialStackModules B.X,
      Vec[B.X] M ∧ Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (hL : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, IsZero A)
    (kc : ℕ) {X : D[B.X]} (Pt' : Retract X Pt) (Yi : Fin (n + 1) → D[B.X])
    (Ti : ∀ i, Retract (Yi i) (Pi i))
    (T : Retract (⨁ Yi) (⨁ Pi)) (hTr : T.r = biproduct.map fun i => (Ti i).r)
    (hp : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[kc] (u - sI ι₀ Pt)) Pt')
    (ht : bigJFixed_spectral_retract
      ((fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[kc] (biproduct.map vi - sI ι₀ (⨁ Pi))) T)
    (hr : ∀ x, r x X = (((List.ofFn fun j => Lc j ι₀).reverse).map (r x)).sum + r x (⨁ Yi))
    (hT₀ : (Ti 0).r ≫ (Ti 0).i = 𝟙 (Pi 0))
    -- the absolute triangle of the glued family and its operators
    {Ua : D[B.X]} {aa : Ua ⟶ complexDual U} {ca : Pt ⟶ Ua⟦(1 : ℤ)⟧}
    (abs : Triangle.mk aa (ψ ≫ tG) ca ∈ distTriang _)
    (xU : U ⟶ U)
    (hxU : complexDualMap xU ≫ ψ ≫ tG = (ψ ≫ tG) ≫ u)
    (Pa : Retract (DerivedCategory.Q.obj F.resolution) Ua)
    (ua : Ua ⟶ Ua)
    (hua : ua ≫ aa = aa ≫ (fun v : complexDual U ⟶ complexDual U => v ≫ v)^[n + kc]
      (complexDualMap xU - complexDualMap (sI ι₀ U)))
    (hsa : (fun v : Pt ⟶ Pt => v ≫ v)^[n + kc] (u - sI ι₀ Pt) ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧')
    (hPa : bigJFixed_spectral_retract ua Pa)
    (hPf : bigJFixed_spectral_retract (xU - sI ι₀ U) Pf)
    (j : (⨁ Yi) ⊞ (pull(g,hP.1,hB.1)).obj M' ≅ ⨁ Pi)
    (hjl : biprod.inl ≫ j.hom = biproduct.map fun i => (Ti i).i)
    -- the absolute comparison map
    (φa : Ua ⟶ Xc) (hφ : Pa.r ≫ Pa.i ≫ φa = φa)
    (hap : aa ≫ ψ = φa ≫ pG) (hcm : ca ≫ φa⟦(1 : ℤ)⟧' = mG)
    (h₀ : IsIso ((homologyFunctor _ 0).map (Pa.i ≫ φa)))
    (h₁ : Epi ((homologyFunctor _ (-1)).map (Pa.i ≫ φa)))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj F.resolution))) :
    ∃ C : G ⟶ P₀.cotangentObject hB.1 hD.1,
      BigJAssembly.SourceNormalization hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf (ψ ≫ C) ∧
      pG ≫ C = pc ∧ (complexDualMap (res 0) ≫ ψ) ≫ C = ψi 0 ≫ c₀ := by
  obtain ⟨d, hcoup, C, J, hpC, hwC, hCt, hdm, harm⟩ :=
    bigJFixed_based_end src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res chain hsrc ι₀ hm lower
      c₀ hc₀ hv
  obtain ⟨hchain, -⟩ := (bigJFixed_coupled_iff Bi Pi Gi τ li ψi tG l ψ (sI ι₀) _ res d).1 hcoup
  obtain ⟨tP, M, hMr, hM, hut, path⟩ := bigJFixed_comb_select_fixed hQ
    (fun A : D[B.X] => A.IsGE (-1)) (sI ι₀) @hs
    (Stacks.DerivedCategory.isGE_of_isZero (isZero_zero _) (-1)) hone r laws detect Pi Gi
    (fun _ => Xc) τ li pi mi tri hchain u hu vi hvi hvm hH hPt hY hl kc Pt' T hp ht hr
  have hkill : (fun v : ⨁ Pi ⟶ ⨁ Pi => v ≫ v)^[kc] (biproduct.map vi - sI ι₀ (⨁ Pi)) ≫
      biproduct.desc mi = 0 := by
    refine bigJFixed_iterate_square_kill _ _ kc ?_
    rw [hone, Preadditive.sub_comp, Category.id_comp, sub_eq_zero]
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [biproduct.ι_map_assoc, biproduct.ι_desc, hvm]
  have hdesc : biproduct.desc mi = T.r ≫ T.i ≫ biproduct.desc mi :=
    bigJFixed_spectral_factor ht hkill
  have hmi : ∀ i, mi i = (Ti i).r ≫ biproduct.ι Yi i ≫ T.i ≫ biproduct.desc mi := by
    intro i
    calc mi i = biproduct.ι Pi i ≫ biproduct.desc mi := (biproduct.ι_desc _ _).symm
      _ = biproduct.ι Pi i ≫ T.r ≫ T.i ≫ biproduct.desc mi := by rw [← hdesc]
      _ = _ := by rw [hTr, biproduct.ι_map_assoc]
  have hfac : ∀ i, ∃ f : Yi i ⟶ (shiftFunctor D[B.X] (1 : ℤ)).obj Xc,
      (Ti i).r ≫ f = biproduct.ι Pi i ≫ J.hom ≫ dc := by
    intro i
    refine Fin.cases ?_ (fun j' => ?_) i
    · exact ⟨(Ti 0).i ≫ biproduct.ι Pi 0 ≫ J.hom ≫ dc, by rw [reassoc_of% hT₀]⟩
    · obtain ⟨h, hh⟩ := harm j'
      refine ⟨biproduct.ι Yi j'.succ ≫ T.i ≫ biproduct.desc mi ≫ h, ?_⟩
      rw [hh, hmi j'.succ]
      simp only [Category.assoc]
  have hlen : ((List.ofFn fun j => Lc j ι₀).reverse).length = n := by
    rw [List.length_reverse, List.length_ofFn]
  have hua' : ua ≫ aa = aa ≫ (fun v : complexDual U ⟶ complexDual U => v ≫ v)^[
      ((List.ofFn fun j => Lc j ι₀).reverse).length + kc]
      (complexDualMap xU - complexDualMap (sI ι₀ U)) := by
    rw [hlen]
    exact hua
  have hsa' : (fun v : Pt ⟶ Pt => v ≫ v)^[((List.ofFn fun j => Lc j ι₀).reverse).length + kc]
      (u - sI ι₀ Pt) ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧' := by
    rw [hlen]
    exact hsa
  exact ⟨C, Stack.bigJFixed_source_apply_op hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf hq p hf
    F HE Tr e₀ comp (sI ι₀) @hs hone Pi Yi Ti ψ tG d J C pG mG lower hpC hCt hdm abs xU u tP
    hxU hut Pa hPf kc Pt' hp ua hua' hsa' hPa M (hMr.trans hTr) hM path hL hfac j hjl φa hφ hap
    hcm h₀ h₁ hz, hpC, hwC⟩

end HodgeAtoms
