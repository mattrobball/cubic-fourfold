module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_sections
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
/-- Combine the ordered normalization of sections, the target projections
and the source comparison into diagonal normalization. -/
theorem bigJFixed_source_diagonal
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
    (q : StackOver.Hom B D)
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
    {X₁ : D[P.X]} (Θ₁ : E₁ ≅ complexDual X₁)
    (v₁ : X₁ ⟶ (pull(t₁,(SDM Z.left),hP.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)))
    (hΘ₁ : pullbackToDual hP.1 (SDM Z.left) t₁ _ ≫ complexDualMap v₁ ≫ Θ₁.inv ≫ φ₁ =
      (pull(t₁,(SDM Z.left),hP.1)).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Z.left) hP.1 hS hD.1 z k.left t₁ D.toBase d₁ pres
          G.presentation).val)
    {X₂ : D[P.X]} (Θ₂ : E₂ ≅ complexDual X₂)
    (v₂ : X₂ ⟶ (pull(t₂,(SDM Z.left),hP.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)))
    (hΘ₂ : pullbackToDual hP.1 (SDM Z.left) t₂ _ ≫ complexDualMap v₂ ≫ Θ₂.inv ≫ φ₂ =
      (pull(t₂,(SDM Z.left),hP.1)).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Z.left) hP.1 hS hD.1 z k.left t₂ D.toBase d₂ pres
          G.presentation).val)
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
    {n : ℕ} {U Y₀ : D[B.X]} {A : Fin (n+1) → D[B.X]} {Zs : Fin n → D[B.X]}
    {opU : U ⟶ U} {opA : ∀ i, A i ⟶ A i} {opZ : ∀ j, Zs j ⟶ Zs j}
    {r : ∀ i, U ⟶ A i} {b : ∀ j, A 0 ⟶ Zs j} {c : ∀ j, A j.succ ⟶ Zs j}
    (weight : bigJFixed_weight_normalization A Zs opU opA opZ r b c)
    {Fs : Fin (n+1) → D[B.X]} {Ns : Fin n → D[B.X]}
    (Pf : Retract Y₀ U) (Ps : ∀ i, Retract (Fs i) (A i)) (Qs : ∀ j, Retract (Ns j) (Zs j))
    (hPf : bigJFixed_spectral_retract opU Pf)
    (hPs : ∀ i, bigJFixed_spectral_retract (opA i) (Ps i))
    (hQs : ∀ j, bigJFixed_spectral_retract (opZ j) (Qs j))
    (hb : ∀ j, opA 0 ≫ b j = b j ≫ opZ j)
    (hc' : ∀ j, opA j.succ ≫ c j = c j ≫ opZ j)
    (σ : (pull((u.vcomp j),hX,hB.1)).obj (complexDual K) ≅ ⨁ Zs)
    (τ : (pull(u,(SDM Z.left),hB.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)) ≅ ⨁ Ns)
    (node : ∀ N : Retract
        ((pull(u,(SDM Z.left),hB.1)).obj (complexDual ((deg(schemeStack Z.left,0)).obj Ω)))
        ((pull((u.vcomp j),hX,hB.1)).obj (complexDual K)),
      N.r = (dmDerivedPullbackCompIso j u hX (SDM Z.left) hB.1).hom.app (complexDual K) ≫
        (pull(u,(SDM Z.left),hB.1)).map (dualPullback hX (SDM Z.left) j K ≫ complexDualMap l) →
      N.i ≫ (dmDerivedPullbackCompIso j u hX (SDM Z.left) hB.1).hom.app (complexDual K) ≫
          (pull(u,(SDM Z.left),hB.1)).map (dualPullback hX (SDM Z.left) j K) =
        (pull(u,(SDM Z.left),hB.1)).map (complexDualMap ((pull(j,hX,(SDM Z.left))).map φX.hom ≫
          (RelativeDmCotangentDescent hX (SDM Z.left) hS hS x z j one₀ e AX pres).val ≫ φ.inv)) →
      (N.r ≫ τ.hom = σ.hom ≫ biproduct.map (fun j => (Qs j).r)) ∧
      N.i ≫ σ.hom = τ.hom ≫ biproduct.map (fun j => (Qs j).i))
    (ψ : complexDual U ⟶ P₀.cotangentObject hB.1 hD.1)
    (src : BigJAssembly.SourceNormalization hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ M' Pf ψ) :
    let V := fun j : Fin n => A j.succ
    let W := fun j : Fin n => Fs j.succ
    let a : U ⟶ (⨁ V) ⊞ A 0 :=
      biprod.lift (biproduct.lift (f := V) (fun j => r j.succ)) (r 0)
    let z₂ := biproduct.lift b ≫ σ.inv
    let w₁ := (biproduct.lift (f := Ns) fun j => biproduct.π W j ≫ (Ps j.succ).i ≫ c j ≫ (Qs j).r) ≫ τ.inv
    let w₂ := (biproduct.lift (f := Ns) fun j => (Ps 0).i ≫ b j ≫ (Qs j).r) ≫ τ.inv
    ∀ (i₁ : (pull(g,hP.1,hB.1)).obj (complexDual X₁) ≅ complexDual (⨁ W)),
    ((pull(g,hP.1,hB.1)).map (complexDualMap v₁) ≫ i₁.hom =
      dualPullback hP.1 hB.1 g _ ≫
        complexDualMap ((dtri((SDM Z.left),hP.1,hB.1,t₁,g,ε₁)).inv.app _) ≫
        complexDualMap w₁) →
    ∀ (i₂ : (pull(g,hP.1,hB.1)).obj (complexDual X₂) ≅ complexDual (Fs 0)),
    ((pull(g,hP.1,hB.1)).map (complexDualMap v₂) ≫ i₂.hom =
      dualPullback hP.1 hB.1 g _ ≫
        complexDualMap ((dtri((SDM Z.left),hP.1,hB.1,t₂,g,ε₂)).inv.app _) ≫
        complexDualMap w₂) →
    (∀ c : Cell(B.X, schemeStack S₀; (u.vcomp j).vcomp x,
        q.left.vcomp ((D.toBase : StackInGroupoids.Hom D.X (schemeStack S₀)).vcomp one₀)),
      pullbackToDual hB.1 hX (u.vcomp j) K ≫ complexDualMap (a ≫ biprod.snd ≫ z₂) ≫ ψ =
        (pull((u.vcomp j),hX,hB.1)).map φX.hom ≫
          (RelativeDmCotangentDescent hX hB.1 hS hD.1 x q.left (u.vcomp j)
            ((D.toBase : StackInGroupoids.Hom D.X (schemeStack S₀)).vcomp one₀) c AX P₀).val) →
    BigJAssembly.DiagonalNormalization hP hB hD k G (Z := Z) δ hS g u z t₁ t₂ hpt m₁ m₀
      hZ₀ p₀ f₀ F₀ := by
  intro V W a z₂ w₁ w₂ i₁ hw₁ i₂ hw₂ amb
  let z₁ := (biproduct.lift (f := Zs) fun j => biproduct.π V j ≫ c j) ≫ σ.inv
  obtain ⟨R,hr,ha,tri,hnode⟩ := bigJFixed_fixed_sections weight Pf Ps Qs hPf hPs hQs hb hc' σ τ
  have h := src.out
  refine h.elim fun hq h => h.elim fun Gf h => h.elim fun Θ h => h.elim fun p h => ?_
  refine h.elim fun hf h => h.elim fun F h => h.elim fun HE h => h.elim fun Tr h => ?_
  refine h.elim fun e₀ h => h.elim fun comp h => h.elim fun Lr h => h.elim fun hLr h => ?_
  refine h.elim fun wm h => h.elim fun Ua h => h.elim fun Sd h => h.elim fun Kc h => ?_
  refine h.elim fun Dn h => h.elim fun Xc h => h.elim fun aa h => h.elim fun ba h => ?_
  refine h.elim fun ca h => h.elim fun ln h => h.elim fun rn h => h.elim fun dn h => ?_
  refine h.elim fun abs h => h.elim fun cut h => h.elim fun Pa h => h.elim fun Rd h => ?_
  refine h.elim fun ua h => h.elim fun va h => h.elim fun sa h => h.elim fun ka h => ?_
  refine h.elim fun ta h => h.elim fun hua h => h.elim fun hva h => h.elim fun hsa h => ?_
  refine h.elim fun hka h => h.elim fun hra h => h.elim fun hda h => h.elim fun hu h => ?_
  refine h.elim fun hu' h => h.elim fun iu h => h.elim fun hv h => h.elim fun hv' h => ?_
  refine h.elim fun iv h => h.elim fun ht h => h.elim fun ht' h => h.elim fun it h => ?_
  refine h.elim fun moving h => h.elim fun j₀ h => h.elim fun hinl h => h.elim fun pc h => ?_
  refine h.elim fun dc h => h.elim fun lower h => h.elim fun φa h => h.elim fun hφ h => ?_
  refine h.elim fun haψ h => h.elim fun hψq h => h.elim fun hrd h => h.elim fun h₀ h => ?_
  refine h.elim fun h₁ h => h.elim fun hz h => ?_
  refine bigJFixed_restricted_normalization hP hB hD k G hS g u z t₁ t₂ hpt hZ₀ p₀ f₀ F₀
    q hq P₀ i hi ε₁ ε₂ d₁ d₂ pres hΩ φ hc Θ₁ v₁ hΘ₁ i₁ hw₁ Θ₂ v₂ hΘ₂ i₂ hw₂ Θ hX j e AX
    φX l hl hK Pf R _ _ hr a ha z₁ z₂ tri ψ amb ?_ p hf F HE Tr e₀ comp Lr hLr wm abs cut
    Pa Rd ua va sa ka ta hua hva hsa hka hra hda hu hu' iu hv hv' iv ht ht' it moving j₀ hinl
    lower φa hφ haψ hψq hrd h₀ h₁ hz h
  intro N hn hi'
  exact hnode N (node N hn hi').1 (node N hn hi').2
end HodgeAtoms.Stack
