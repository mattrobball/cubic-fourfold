module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_binary_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_arrow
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
/-- **Evaluation on the open part.** The product theory splits into the two sides of the cut
and a rest; each side is dual to sections with its evaluation at the cut; the sections of the
glued curve sit in the normalization triangle with a fixed retract compatible with the node.
Then the fixed part plus the pulled back rest carries the coincidence triangle, its second
lift vanishes on the rest and its fixed component is the node map. -/
theorem bigJFixed_arms_evaluation
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    {Z : Over (Spec (CommRingCat.of ℂ))}
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (g : StackInGroupoids.Hom B.X P.X) (u : StackInGroupoids.Hom B.X (schemeStack Z.left))
    (z : StackInGroupoids.Hom (schemeStack Z.left) (schemeStack (Spec (CommRingCat.of ℂ))))
    (t₁ t₂ : StackInGroupoids.Hom P.X (schemeStack Z.left))
    -- the map to the base of the product theory and its cotangent presentation
    (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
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
    {δn : (pull((u.vcomp j),hX,hB.1)).obj (complexDual K) ⟶ U⟦(1 : ℤ)⟧}
    (norm : Triangle.mk a (biprod.desc z₁ (-z₂)) δn ∈ distTriang _)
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
      δn ≫ Pf.r⟦(1 : ℤ)⟧' ≫ Pf.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δn ∧
      R.i ≫ biprod.desc z₁ (-z₂) ≫ N.r = biprod.desc w₁ (-w₂))
    -- the map from the fixed part to the cotangent complex
    (ψf : Gf ⟶ P₀.cotangentObject hB.1 hD.1) (hψ : Θ.inv ≫ ψf = complexDualMap Pf.r ≫ ψ) :
    ∃ T : CoincidenceTriangle hB.1 hS G (Gf ⊞ (pull(g,hP.1,hB.1)).obj M') t₁ t₂ z D.toBase g u
        ε₁ ε₂ d₁ d₂ pres φ,
      T.ω₂ ≫ T.j ≫ biprod.snd = 0 ∧
      ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hB.1,0,Ω) ≫ (T.ω₂ ≫ T.j) ≫ biprod.fst ≫ ψf =
          (pull(u,(SDM Z.left),hB.1)).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val := by
  obtain ⟨N, hN, hn, mk⟩ := Stack.bigJFixed_augmented_binary_triangle hB.1 hS G i hi z D.toBase g u
    ε₁ ε₂ d₁ d₂ pres hΩ φ Θ₁ v₁ hΘ₁ i₁ hw₁ Θ₂ v₂ hΘ₂ i₂ hw₂ Θ hX j e AX P₀ φX l hl hK Pf R r₁ r₂
    hr a ha z₁ z₂ norm ψ ψf hψ amb
  obtain ⟨n1, n2, n3⟩ := node N hN hn
  exact mk n1 n2 n3

set_option cleanup.letToHave false in
/-- **The node map with the moving lift.** If the second lift of the coincidence triangle on
the fixed part plus the rest vanishes on the rest, then the node map computed with any lift of
the rest is the node map of the fixed part. -/
theorem bigJFixed_arms_node
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    {Z : Over (Spec (CommRingCat.of ℂ))}
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (g : StackInGroupoids.Hom B.X P.X) (u : StackInGroupoids.Hom B.X (schemeStack Z.left))
    (z : StackInGroupoids.Hom (schemeStack Z.left) (schemeStack (Spec (CommRingCat.of ℂ))))
    (t₁ t₂ : StackInGroupoids.Hom P.X (schemeStack Z.left))
    (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
    {M' : D[P.X]}
    -- the cells of the cut and the cotangent module of the target
    (ε₁ : Cell(B.X, schemeStack Z.left; g.vcomp t₁, u))
    (ε₂ : Cell(B.X, schemeStack Z.left; g.vcomp t₂, u))
    (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
    (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
    (pres : RelativeDmCotangentPresentation z) {Ω : Mod[schemeStack Z.left]}
    (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
    {Gf : D[B.X]} (ψf : Gf ⟶ P₀.cotangentObject hB.1 hD.1)
    (wm : (pull(g,hP.1,hB.1)).obj M' ⟶ P₀.cotangentObject hB.1 hD.1)
    (ev : ∃ T : CoincidenceTriangle hB.1 hS G (Gf ⊞ (pull(g,hP.1,hB.1)).obj M') t₁ t₂ z D.toBase g u
        ε₁ ε₂ d₁ d₂ pres φ,
      T.ω₂ ≫ T.j ≫ biprod.snd = 0 ∧
      ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hB.1,0,Ω) ≫ (T.ω₂ ≫ T.j) ≫ biprod.fst ≫ ψf =
          (pull(u,(SDM Z.left),hB.1)).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val) :
    ∃ T : CoincidenceTriangle hB.1 hS G (Gf ⊞ (pull(g,hP.1,hB.1)).obj M') t₁ t₂ z D.toBase g u
        ε₁ ε₂ d₁ d₂ pres φ,
      ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hB.1,0,Ω) ≫ (T.ω₂ ≫ T.j) ≫ biprod.desc ψf wm =
          (pull(u,(SDM Z.left),hB.1)).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val := by
  obtain ⟨T, hs, hT⟩ := ev
  exact ⟨T, fun dQ =>
    (comp_biprod_desc_of_comp_snd_eq_zero _ T.ω₂ T.j hs ψf wm).trans (hT dQ)⟩

set_option cleanup.letToHave false in
/-- **Source on the open part.** Given the coincidence triangle on the fixed part plus the
pulled back rest, with its node map for the lift of the rest, the data asked of the open part
by the binary class follow from: the fixed theory pulled back from the fixed locus, the
absolute triangle of the glued family, the cut of the domain term, the fixed retracts with
one operator on every term, the splitting of the cut domain term and the moving lift of the rest. -/
theorem bigJFixed_arms_source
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
    {M' : D[P.X]}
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
    -- the fixed part of the relative theory, a retract of the dual of the glued sections
    {Gf U : D[B.X]} (ψ : complexDual U ⟶ P₀.cotangentObject hB.1 hD.1)
    (Lr : Retract Gf (complexDual U))
    (wm : (pull(g,hP.1,hB.1)).obj M' ⟶ P₀.cotangentObject hB.1 hD.1)
    (ev : ∃ T : CoincidenceTriangle hB.1 hS G (Gf ⊞ (pull(g,hP.1,hB.1)).obj M') t₁ t₂ z D.toBase g u
        ε₁ ε₂ d₁ d₂ pres φ,
      ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hB.1,0,Ω) ≫ (T.ω₂ ≫ T.j) ≫ biprod.desc (Lr.i ≫ ψ) wm =
          (pull(u,(SDM Z.left),hB.1)).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val)
    -- FIXED THEORY on the open part, pulled back from the fixed locus
    (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
    (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
    (HE : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
    (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
      q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
    (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))
    (comp : F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀)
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
    ∃ (q : StackOver.Hom B D) (_ : q.left = g.vcomp k.left)
      (M : DerivedCategory (DifferentialStackModules B.X))
      (P₀ : RelativeDmCotangentPresentation q.left)
      (ψ₀ : M ⟶ P₀.cotangentObject hB.1 hD.1)
      (_ : IsIso ((homologyFunctor _ 0).map ψ₀))
      (_ : Epi ((homologyFunctor _ (-1)).map ψ₀))
      (ε₁ : Cell(B.X, schemeStack Z.left; g.vcomp t₁, u))
      (ε₂ : Cell(B.X, schemeStack Z.left; g.vcomp t₂, u))
      (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
      (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
      (pres : RelativeDmCotangentPresentation z) (Ω : Mod[schemeStack Z.left])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
      (_ : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison B.X).inv).obj (dmModulePullbackObj (SDM Z.left) hB.1 u Ω)) δ)
      (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
      (tri : CoincidenceTriangle hB.1 hS G M t₁ t₂ z D.toBase g u ε₁ ε₂ d₁ d₂ pres φ)
      (_ : ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z,
          q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hB.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ₀ =
          (dmStackDerivedPullback u (SDM Z.left) hB.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val)
      (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
      (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
      (_ : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
      (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
        q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
      (α₀ : DerivedCategory.Q.obj F.resolution ⟶ M)
      (δ₀ : Tr.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj F.resolution)⟦(1 : ℤ)⟧)
      (_ : Triangle.mk α₀ (ψ₀ ≫ Tr.transitivity) δ₀ ∈
        distTriang (DerivedCategory (DifferentialStackModules B.X)))
      (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
        p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀))),
      F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀ := by
  obtain ⟨T, hT⟩ := ev
  obtain ⟨en, tri, i0, e1⟩ := bigJFixed_normalized_arrow abs cut Pa Lr Rd ua va sa ka ta hua hva hsa
    hka hra hda hu hu' iu hv hv' iv ht ht' it moving j₀ hinl lower φa ψ hφ haψ hψq hrd h₀ h₁ hz
    wm hw
  exact ⟨q, hq, Gf ⊞ (pull(g,hP.1,hB.1)).obj M', P₀, biprod.desc (Lr.i ≫ ψ) wm,
    i0, e1, ε₁, ε₂, d₁, d₂, pres, Ω, hΩ, hc, φ, T, hT, p, hf, F, HE, Tr,
    (Pa.i ≫ aa ≫ Lr.r) ≫ biprod.inl, en, tri, e₀, comp⟩

set_option cleanup.letToHave false in
/-- **The normalization on the open part, from its evaluation and source inputs.**
The data asked of the open part by the binary class of the arm product with the
centre (the coincidence triangle, the node map and the source triangle) follow
from: a decomposition of the product theory into the two sides of the cut and a
rest, the evaluation maps of the two sides with their duals, the normalization
triangle of the glued sections with its fixed retract, and the absolute and
domain triangles with their retracts, operators and the moving lift. -/
theorem bigJFixed_arms_norm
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
    {δn : (pull((u.vcomp j),hX,hB.1)).obj (complexDual K) ⟶ U⟦(1 : ℤ)⟧}
    (norm : Triangle.mk a (biprod.desc z₁ (-z₂)) δn ∈ distTriang _)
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
      δn ≫ Pf.r⟦(1 : ℤ)⟧' ≫ Pf.i⟦(1 : ℤ)⟧' = N.r ≫ N.i ≫ δn ∧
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
    ∃ (q : StackOver.Hom B D) (_ : q.left = g.vcomp k.left)
      (M : DerivedCategory (DifferentialStackModules B.X))
      (P₀ : RelativeDmCotangentPresentation q.left)
      (ψ₀ : M ⟶ P₀.cotangentObject hB.1 hD.1)
      (_ : IsIso ((homologyFunctor _ 0).map ψ₀))
      (_ : Epi ((homologyFunctor _ (-1)).map ψ₀))
      (ε₁ : Cell(B.X, schemeStack Z.left; g.vcomp t₁, u))
      (ε₂ : Cell(B.X, schemeStack Z.left; g.vcomp t₂, u))
      (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
      (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
      (pres : RelativeDmCotangentPresentation z) (Ω : Mod[schemeStack Z.left])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
      (_ : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison B.X).inv).obj (dmModulePullbackObj (SDM Z.left) hB.1 u Ω)) δ)
      (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
      (tri : CoincidenceTriangle hB.1 hS G M t₁ t₂ z D.toBase g u ε₁ ε₂ d₁ d₂ pres φ)
      (_ : ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z,
          q.left.vcomp D.toBase),
        single(u,(SDM Z.left),hB.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ₀ =
          (dmStackDerivedPullback u (SDM Z.left) hB.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
              P₀).val)
      (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
      (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
      (_ : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
      (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
        q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
      (α₀ : DerivedCategory.Q.obj F.resolution ⟶ M)
      (δ₀ : Tr.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj F.resolution)⟦(1 : ℤ)⟧)
      (_ : Triangle.mk α₀ (ψ₀ ≫ Tr.transitivity) δ₀ ∈
        distTriang (DerivedCategory (DifferentialStackModules B.X)))
      (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
        p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀))),
      F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀ := by
  exact bigJFixed_arms_source hP hB hD k G hS g u z t₁ t₂ hpt hZ₀ p₀ f₀ F₀ q hq P₀ ε₁ ε₂ d₁ d₂
    pres hΩ φ hc ψ Lr wm
    (bigJFixed_arms_node hP hB hD k G hS g u z t₁ t₂ q P₀ ε₁ ε₂ d₁ d₂ pres φ (Lr.i ≫ ψ) wm
      (bigJFixed_arms_evaluation hP hB hD k G hS g u z t₁ t₂ q P₀ i hi ε₁ ε₂ d₁ d₂ pres hΩ φ
        Θ₁ v₁ hΘ₁ i₁ hw₁ Θ₂ v₂ hΘ₂ i₂ hw₂ Θ hX j e AX φX l hl hK Pf R r₁ r₂ hr a ha z₁ z₂ norm
        ψ amb node (Lr.i ≫ ψ) hLr))
    p hf F HE Tr e₀ comp abs cut Pa Rd ua va sa ka ta hua hva hsa hka hra hda hu hu' iu hv hv'
    iv ht ht' it moving j₀ hinl lower φa hφ haψ hψq hrd h₀ h₁ hz hw

end HodgeAtoms.Stack
