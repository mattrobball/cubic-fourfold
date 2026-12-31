module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arms_norm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_restricted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comp_biprod_desc
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "dtri(" hY "," hM "," hN "," t "," g "," c ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN c
/-- Derived pullback along a map of Deligne–Mumford stacks. -/
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
/-- The identity of the base point. -/
local notation "one₀" => 𝟙 (StackInGroupoids.toSchPseudofunctor (schemeStack S₀))

set_option cleanup.letToHave false in
/-- Construct diagonal normalization from the triangle on the fixed
sections and the comparison of the source theories. -/
theorem bigJFixed_restricted_normalization
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    {Z : Over (Spec (CommRingCat.of ℂ))}
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (g : StackInGroupoids.Hom B.X P.X) (u : StackInGroupoids.Hom B.X (schemeStack Z.left))
    (z : StackInGroupoids.Hom (schemeStack Z.left) (schemeStack (Spec (CommRingCat.of ℂ))))
    (t₁ t₂ : StackInGroupoids.Hom P.X (schemeStack Z.left))
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0) {m₁ m₀ : ℕ}
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack S₀) p₀.left hZ₀.1 hpt.1)
    {δ : ℕ}
    (q : StackOver.Hom B D) (hq : q.left = g.vcomp k.left)
    (P₀ : RelativeDmCotangentPresentation q.left)
    -- EVALUATION 1: the product theory splits into the two sides of the cut and a rest
    {E₁ E₂ M' : D[P.X]}
    {φ₁ : E₁ ⟶ G.presentation.cotangentObject hP.1 hD.1}
    {φ₂ : E₂ ⟶ G.presentation.cotangentObject hP.1 hD.1}
    (i : (E₁ ⊞ E₂) ⊞ M' ≅ DerivedCategory.Q.obj G.resolution)
    (hi : biprod.inl ≫ i.hom ≫ G.morphism = biprod.desc φ₁ φ₂)
    -- the cells of the cut and the cotangent module of the target
    (ε₁ : Cell(B.X, schemeStack Z.left; g.vcomp t₁, u))
    (ε₂ : Cell(B.X, schemeStack Z.left; g.vcomp t₂, u))
    (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
    (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
    (pres : RelativeDmCotangentPresentation z) {Ω : Mod[schemeStack Z.left]}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
    (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
    (hc : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison B.X).inv).obj (dmModulePullbackObj (SDM Z.left) hB.1 u Ω)) δ)
    -- EVALUATION 3: each side is dual to sections, with its evaluation at the cut
    {Y₀ Y₁ Y₂ Gf : D[B.X]}
    {w₁ : Y₁ ⟶ (pull(u,(SDM Z.left),hB.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω))}
    {w₂ : Y₂ ⟶ (pull(u,(SDM Z.left),hB.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω))}
    {X₁ : D[P.X]} (Θ₁ : E₁ ≅ complexDual X₁)
    (v₁ : X₁ ⟶ (pull(t₁,(SDM Z.left),hP.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)))
    (hΘ₁ : pullbackToDual hP.1 (SDM Z.left) t₁ _ ≫ complexDualMap v₁ ≫ Θ₁.inv ≫ φ₁ =
      (pull(t₁,(SDM Z.left),hP.1)).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Z.left) hP.1 hS hD.1 z k.left t₁ D.toBase d₁ pres
          G.presentation).val)
    (i₁ : (pull(g,hP.1,hB.1)).obj (complexDual X₁) ≅ complexDual Y₁)
    (hw₁ : (pull(g,hP.1,hB.1)).map (complexDualMap v₁) ≫ i₁.hom =
      dualPullback hP.1 hB.1 g _ ≫
        complexDualMap ((dtri((SDM Z.left),hP.1,hB.1,t₁,g,ε₁)).inv.app _) ≫
        complexDualMap w₁)
    {X₂ : D[P.X]} (Θ₂ : E₂ ≅ complexDual X₂)
    (v₂ : X₂ ⟶ (pull(t₂,(SDM Z.left),hP.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)))
    (hΘ₂ : pullbackToDual hP.1 (SDM Z.left) t₂ _ ≫ complexDualMap v₂ ≫ Θ₂.inv ≫ φ₂ =
      (pull(t₂,(SDM Z.left),hP.1)).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Z.left) hP.1 hS hD.1 z k.left t₂ D.toBase d₂ pres
          G.presentation).val)
    (i₂ : (pull(g,hP.1,hB.1)).obj (complexDual X₂) ≅ complexDual Y₂)
    (hw₂ : (pull(g,hP.1,hB.1)).map (complexDualMap v₂) ≫ i₂.hom =
      dualPullback hP.1 hB.1 g _ ≫
        complexDualMap ((dtri((SDM Z.left),hP.1,hB.1,t₂,g,ε₂)).inv.app _) ≫
        complexDualMap w₂)
    (Θ : Gf ≅ complexDual Y₀)
    -- EVALUATION 4: the ambient target of the node and its cotangent bundle
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {x : X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor}
    (j : (schemeStack Z.left).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : Cell(schemeStack Z.left, schemeStack S₀; j.vcomp x, z.vcomp one₀))
    (AX : RelativeDmCotangentPresentation x)
    {K : D[X]} (φX : K ≅ AX.cotangentObject hX hS)
    (l : (deg(schemeStack Z.left,0)).obj Ω ⟶ (pull(j,hX,(SDM Z.left))).obj K)
    (hl : l ≫ (pull(j,hX,(SDM Z.left))).map φX.hom ≫
      (RelativeDmCotangentDescent hX (SDM Z.left) hS hS x z j one₀ e AX pres).val = φ.hom)
    (hK : IsBundleComplex K)
    -- NORMALIZATION: sections of the glued curve, of the two sides, and the fixed retracts
    {U V₁ V₂ : D[B.X]} (Pf : Retract Y₀ U) (R : Retract (Y₁ ⊞ Y₂) (V₁ ⊞ V₂))
    (r₁ : V₁ ⟶ Y₁) (r₂ : V₂ ⟶ Y₂) (hr : R.r = biprod.map r₁ r₂)
    (a : U ⟶ V₁ ⊞ V₂) (ha : a ≫ R.r ≫ R.i = Pf.r ≫ Pf.i ≫ a)
    (z₁ : V₁ ⟶ (pull((u.vcomp j),hX,hB.1)).obj (complexDual K))
    (z₂ : V₂ ⟶ (pull((u.vcomp j),hX,hB.1)).obj (complexDual K))
    (hfixed : ∃ δ : (pull(u,(SDM Z.left),hB.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)) ⟶ Y₀⟦(1 : ℤ)⟧, Triangle.mk (Pf.i ≫ a ≫ R.r) (biprod.desc w₁ (-w₂)) δ ∈ distTriang D[B.X])
    (ψ : complexDual U ⟶ P₀.cotangentObject hB.1 hD.1)
    (amb : ∀ c : Cell(B.X, schemeStack S₀; (u.vcomp j).vcomp x,
        q.left.vcomp ((D.toBase : StackInGroupoids.Hom D.X (schemeStack S₀)).vcomp one₀)),
      pullbackToDual hB.1 hX (u.vcomp j) K ≫ complexDualMap (a ≫ biprod.snd ≫ z₂) ≫ ψ =
        (pull((u.vcomp j),hX,hB.1)).map φX.hom ≫
          (RelativeDmCotangentDescent hX hB.1 hS hD.1 x q.left (u.vcomp j)
            ((D.toBase : StackInGroupoids.Hom D.X (schemeStack S₀)).vcomp one₀) c AX P₀).val)
    -- NODE: the node retract commutes with the evaluation, the boundary and the two sides
    (node : ∀ N : Retract
        ((pull(u,(SDM Z.left),hB.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)))
        ((pull((u.vcomp j),hX,hB.1)).obj (complexDual K)),
      N.r = (dmDerivedPullbackCompIso j u hX (SDM Z.left) hB.1).hom.app (complexDual K) ≫
        (pull(u,(SDM Z.left),hB.1)).map (dualPullback hX (SDM Z.left) j K ≫ complexDualMap l) →
      N.i ≫ (dmDerivedPullbackCompIso j u hX (SDM Z.left) hB.1).hom.app (complexDual K) ≫
          (pull(u,(SDM Z.left),hB.1)).map (dualPullback hX (SDM Z.left) j K) =
        (pull(u,(SDM Z.left),hB.1)).map (complexDualMap ((pull(j,hX,(SDM Z.left))).map φX.hom ≫
          (RelativeDmCotangentDescent hX (SDM Z.left) hS hS x z j one₀ e AX pres).val ≫ φ.inv)) →
      biprod.desc z₁ (-z₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc z₁ (-z₂) ∧
      R.i ≫ biprod.desc z₁ (-z₂) ≫ N.r = biprod.desc w₁ (-w₂))
    -- FIXED THEORY on the open part, pulled back from the fixed locus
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
    -- SOURCE 1: the absolute triangle of the glued family and the cut of the domain term
    {Ua Sd Kc Dn Xc : D[B.X]}
    {aa : Ua ⟶ complexDual U} {ba : complexDual U ⟶ Sd} {ca : Sd ⟶ Ua⟦(1 : ℤ)⟧}
    {ln : Kc ⟶ Sd} {rn : Sd ⟶ Tr.pullback⟦(1 : ℤ)⟧} {dn : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Kc⟦(1 : ℤ)⟧}
    (abs : Triangle.mk aa ba ca ∈ distTriang _)
    (cut : Triangle.mk ln rn dn ∈ distTriang _)
    -- SOURCE 2: the fixed retracts; the relative one is dual to the retract of the sections
    (Pa : Retract (DerivedCategory.Q.obj F.resolution) Ua)
    (Rd : Retract Dn (Tr.pullback⟦(1 : ℤ)⟧))
    -- SOURCE 3: one operator on every term, zero exactly on the fixed parts
    (ua : Ua ⟶ Ua) (va : complexDual U ⟶ complexDual U) (sa : Sd ⟶ Sd) (ka : Kc ⟶ Kc)
    (ta : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Tr.pullback⟦(1 : ℤ)⟧)
    (hua : ua ≫ aa = aa ≫ va) (hva : va ≫ ba = ba ≫ sa) (hsa : sa ≫ ca = ca ≫ ua⟦(1 : ℤ)⟧')
    (hka : ka ≫ ln = ln ≫ sa) (hra : sa ≫ rn = rn ≫ ta) (hda : ta ≫ dn = dn ≫ ka⟦(1 : ℤ)⟧')
    (hu : Pa.i ≫ ua = 0) (hu' : ua ≫ Pa.r = 0) (iu : IsIso (ua + Pa.r ≫ Pa.i))
    (hv : Lr.i ≫ va = 0) (hv' : va ≫ Lr.r = 0) (iv : IsIso (va + Lr.r ≫ Lr.i))
    (ht : Rd.i ≫ ta = 0) (ht' : ta ≫ Rd.r = 0) (it : IsIso (ta + Rd.r ≫ Rd.i))
    (moving : IsIso ka)
    -- SOURCE 4: the cut domain term is its fixed part plus the pulled back rest
    (j₀ : Dn ⊞ (pull(g,hP.1,hB.1)).obj M' ≅ Tr.pullback⟦(1 : ℤ)⟧)
    (hinl : biprod.inl ≫ j₀.hom = Rd.i)
    -- SOURCE 5: the cotangent triangle of the open part and the comparison maps
    {pc : Xc ⟶ P₀.cotangentObject hB.1 hD.1} {dc : Tr.pullback⟦(1 : ℤ)⟧ ⟶ Xc⟦(1 : ℤ)⟧}
    (lower : Triangle.mk pc Tr.transitivity dc ∈ distTriang _)
    (φa : Ua ⟶ Xc) (hφ : Pa.r ≫ Pa.i ≫ φa = φa)
    (haψ : aa ≫ ψ = φa ≫ pc) (hψq : ψ ≫ Tr.transitivity = ba ≫ rn)
    (hrd : rn ≫ dc = ca ≫ φa⟦(1 : ℤ)⟧')
    (h₀ : IsIso ((homologyFunctor _ 0).map (Pa.i ≫ φa)))
    (h₁ : Epi ((homologyFunctor _ (-1)).map (Pa.i ≫ φa)))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj F.resolution)))
    -- SOURCE 6: the lift of the rest is a moving lift
    (hw : wm ≫ Tr.transitivity = biprod.inr ≫ j₀.hom) :
    BigJAssembly.DiagonalNormalization hP hB hD k G (Z := Z) δ hS g u z t₁ t₂ hpt m₁ m₀
      hZ₀ p₀ f₀ F₀ := by
  obtain ⟨N,hN,hn,mk⟩ := bigJFixed_augmented_restricted hB.1 hS G i hi z D.toBase g u
    ε₁ ε₂ d₁ d₂ pres hΩ φ Θ₁ v₁ hΘ₁ i₁ hw₁ Θ₂ v₂ hΘ₂ i₂ hw₂ Θ hX j e AX P₀ φX l hl hK Pf R r₁ r₂
    hr a ha z₁ z₂ hfixed ψ (Lr.i ≫ ψ) hLr amb
  obtain ⟨hb,hvnode⟩ := node N hN hn
  constructor
  exact bigJFixed_arms_source hP hB hD k G hS g u z t₁ t₂ hpt hZ₀ p₀ f₀ F₀ q hq P₀ ε₁ ε₂ d₁ d₂
    pres hΩ φ hc ψ Lr wm
    (bigJFixed_arms_node hP hB hD k G hS g u z t₁ t₂ q P₀ ε₁ ε₂ d₁ d₂ pres φ (Lr.i ≫ ψ) wm
      (mk hb hvnode))
    p hf F HE Tr e₀ comp abs cut Pa Rd ua va sa ka ta hua hva hsa hka hra hda hu hu' iu hv hv'
    iv ht ht' it moving j₀ hinl lower φa hφ haψ hψq hrd h₀ h₁ hz hw

end HodgeAtoms.Stack
