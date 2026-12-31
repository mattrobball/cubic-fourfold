module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_meet
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_node_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_amb
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "pt₀" => (⟨schemeStack SC, 𝟙 (schemeStack SC).toSchPseudofunctor⟩ : StackOver SC)
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z
local notation "dtri(" hY "," hM "," hN "," t "," g "," c ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN c

set_option cleanup.letToHave false in
seal stableMapDMRealization in
/-- **The diagonal normalization of the ordered part from its geometry and its series.** The source
comparison on the ordered part, the node of the power in its coordinates and the ambient equation of
the node are put together: what is left are the product theory with its sections, the retract of the
cotangent complexes along the inclusion of the component, the based pieces of the ordered curve with
their fixed summands at the trivial character, and the values of the sections at the marks. -/
theorem bigJFixed_positive_tail
    {C₀ : StackOver SC}
    {n : ℕ}
    {R : Fin n → StackOver SC}
    {hC₀ : IsSeparatedDMFiniteType C₀}
    {hR : ∀ j, IsSeparatedDMFiniteType (R j)}
    {A₀ : StackOver SC}
    {l₀ : ℤ}
    {hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀}
    {i₀ : StackOver.Hom C₀ A₀}
    {E₀ : RelativePerfectObstructionTheory i₀.left hC₀.1 hA₀.1}
    {A : Fin n → StackOver SC}
    {l : Fin n → ℤ}
    {hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j)}
    {i : ∀ j, StackOver.Hom (R j) (A j)}
    {E : ∀ j, RelativePerfectObstructionTheory (i j).left (hR j).1 (hA j).1}
    {ρ₁ ρ₀ : ℕ}
    {s₁ s₀ : Fin n → ℕ}
    {T : StackOver SC}
    {hT : IsSeparatedDMFiniteType T}
    {τ₀ : StackOver.Hom T C₀}
    {τ : ∀ j, StackOver.Hom T (R j)}
    {U : Σ d : ℤ, rationalChowGroup T.X d}
    (th : BigJProductTheory hC₀ hR hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hT τ₀ τ U)
    {P B D : StackOver SC}
    (hP : IsSeparatedDMFiniteType P)
    (hB : IsSeparatedDMFiniteType B)
    {dD : ℤ}
    (hD : SmoothAlgebraicStackOfDimension D dD)
    {Kc Ac : StackInGroupoids.{0}}
    {hKc : IsDeligneMumford Kc}
    {hAc : IsAlgebraicStack Ac}
    (k : StackOver.Hom P D)
    {ic : St Kc ⟶ St Ac}
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    {Ec : RelativePerfectObstructionTheory ic hKc hAc}
    {x : St P.X ⟶ St T.toOver.left}
    {y : St P.X ⟶ St Kc}
    {L : TheorySummand th.G G x}
    {Rc : TheorySummand Ec G y}
    (h : L.IsSum Rc)
    {V₂ M₂ : D[Kc]}
    (k₂ : V₂ ⊞ M₂ ≅ Q.obj Ec.resolution)
    {Yv Fv : SmoothProjectiveComplexVariety} (iv : Fv.over ⟶ Yv.over)
    (PY : RelativeDmCotangentPresentation (sm Yv.over.hom))
    (PF : RelativeDmCotangentPresentation (sm Fv.over.hom))
    (ci : (sm iv.left ≫ sm Yv.over.hom : rep Fv.over.left ⟶ rep SC) ≅ sm Fv.over.hom ≫ 𝟙 (rep SC))
    (Pc : Retract (PF.cotangentObject (dm Fv.over.left) bas) ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (PY.cotangentObject (dm Yv.over.left) bas)))
    (hPc : Pc.r = (RelativeDmCotangentDescent (dm Yv.over.left) (dm Fv.over.left) bas bas (sm Yv.over.hom) (sm Fv.over.hom) (sm iv.left) (𝟙 _) (ci) PY PF).val)
    {BY : D[schemeStack Yv.over.left]}
    (hBY : IsBundleComplex BY)
    (φY : BY ≅ (PY.cotangentObject (dm Yv.over.left) bas))
    (hKF : IsBundleComplex (PF.cotangentObject (dm Fv.over.left) bas))
    (eT : (dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY) ≅ complexDual ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (PY.cotangentObject (dm Yv.over.left) bas)))
    (Rt : Retract (complexDual (PF.cotangentObject (dm Fv.over.left) bas)) ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY)))
    (hRti : Rt.i = complexDualMap Pc.r ≫ eT.inv)
    (hRtr : Rt.r = eT.hom ≫ complexDualMap Pc.i)
    (Jn : schemePower Fv.over (n+1) ⟶ schemePower Yv.over (n+1))
    (hk : ∀ k : Fin (n+1), (sm pr(Fv.over,(n+1),k) ≫ sm iv.left : rep (schemePower Fv.over (n+1)).left ⟶ rep Yv.over.left) =
      sm Jn.left ≫ sm pr(Yv.over,(n+1),k))
    (LY : RelativeDmCotangentPresentation (sm (schemePower Yv.over (n+1)).hom))
    (LF : RelativeDmCotangentPresentation (sm (schemePower Fv.over (n+1)).hom))
    (cJ : (sm Jn.left ≫ sm (schemePower Yv.over (n+1)).hom : rep (schemePower Fv.over (n+1)).left ⟶ rep SC) ≅
      sm (schemePower Fv.over (n+1)).hom ≫ 𝟙 (rep SC))
    {Kx : D[schemeStack (schemePower Yv.over (n+1)).left]}
    (hKx : IsBundleComplex Kx)
    (φX : Kx ≅ LY.cotangentObject (dm (schemePower Yv.over (n+1)).left) bas)
    {Ω : DifferentialStackModules (schemeStack (schemePower Fv.over (n + 1)).left)}
    (φ : (deg((schemeStack (schemePower Fv.over (n+1)).left),0)).obj Ω ≅ LF.cotangentObject (dm (schemePower Fv.over (n+1)).left) bas)
    (u : St B.X ⟶ rep (schemePower Fv.over (n+1)).left)
    (t t₂ : St P.X ⟶ rep (schemePower Fv.over (n + 1)).left)
    (e : t ≫ sm (schemePower Fv.over (n + 1)).hom ≅ k.left ≫ D.toBase)
    (ei : ∀ j : Fin (n + 1), (t ≫ sm pr(Fv.over,n + 1,j)) ≫ sm Fv.over.hom ≅ k.left ≫ D.toBase)
    {V₀ M₀ X₀ : D[C₀.toOver.left]}
    (k₀ : V₀ ⊞ M₀ ≅ Q.obj E₀.resolution)
    (Θ₀ : V₀ ≅ complexDual X₀)
    (ev₀ : St C₀.toOver.left ⟶ rep Fv.over.left)
    (dt₀ : ev₀ ≫ sm Fv.over.hom ≅ i₀.left ≫ A₀.toBase)
    (a₀ : X₀ ⟶ (dmStackDerivedPullback ev₀ (dm Fv.over.left) hC₀.1).obj (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    (h₀ : pullbackToDual hC₀.1 (dm Fv.over.left) ev₀ (PF.cotangentObject (dm Fv.over.left) bas) ≫ complexDualMap a₀ ≫ Θ₀.inv ≫
        ((biprod.inl : V₀ ⟶ V₀ ⊞ M₀) ≫ k₀.hom ≫ E₀.morphism) =
      (RelativeDmCotangentDescent (dm Fv.over.left) hC₀.1 bas hA₀.1 (sm Fv.over.hom) i₀.left ev₀
          A₀.toBase dt₀ PF E₀.presentation).val)
    (ε₀ : (x ≫ τ₀.left) ≫ ev₀ ≅ t ≫ sm pr(Fv.over,n + 1,Fin.last n))
    (β₀ : (L.base ≫ th.seed.base) ≫ A₀.toBase ≅ D.toBase)
    (Z : Fin (n+1) → D[P.X])
    (z₀ : Z (Fin.last n) ≅ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).obj X₀)
    (c₀ : (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).obj (complexDual X₀) ≅
      complexDual ((dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).obj X₀))
    (hc₀ : c₀.hom = dualPullback hC₀.1 hP.1 (x ≫ τ₀.left) X₀)
    {V N X : ∀ j, D[(R j).toOver.left]}
    (kk : ∀ j, V j ⊞ N j ≅ Q.obj (E j).resolution)
    (Θ : ∀ j, V j ≅ complexDual (X j))
    (ev : ∀ j, St (R j).toOver.left ⟶ rep Fv.over.left)
    (dt : ∀ j, ev j ≫ sm Fv.over.hom ≅ (i j).left ≫ (A j).toBase)
    (a : ∀ j, X j ⟶ (dmStackDerivedPullback (ev j) (dm Fv.over.left) (hR j).1).obj (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    (ha : ∀ j, pullbackToDual (hR j).1 (dm Fv.over.left) (ev j) (PF.cotangentObject (dm Fv.over.left) bas) ≫ complexDualMap (a j) ≫
        (Θ j).inv ≫ ((biprod.inl : V j ⟶ V j ⊞ N j) ≫ (kk j).hom ≫ (E j).morphism) =
      (RelativeDmCotangentDescent (dm Fv.over.left) (hR j).1 bas (hA j).1 (sm Fv.over.hom) (i j).left
          (ev j) (A j).toBase (dt j) PF (E j).presentation).val)
    (εr : ∀ j : Fin n, (x ≫ (τ j).left) ≫ ev j ≅ t ≫ sm pr(Fv.over,n + 1,j.castSucc))
    (β : ∀ j, (L.base ≫ (th.arm j).base) ≫ (A j).toBase ≅ D.toBase)
    (z : ∀ j : Fin n, Z j.castSucc ≅ (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).obj (X j))
    (c : ∀ j, (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).obj (complexDual (X j)) ≅
      complexDual ((dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).obj (X j)))
    (hc : ∀ j, (c j).hom = dualPullback (hR j).1 hP.1 (x ≫ (τ j).left) (X j))
    {X₂ : D[Kc]}
    (Θ₂ : V₂ ≅ complexDual X₂)
    (c₂ : (dmStackDerivedPullback y hKc hP.1).obj (complexDual X₂) ≅
      complexDual ((dmStackDerivedPullback y hKc hP.1).obj X₂))
    (hc₂ : c₂.hom = dualPullback hKc hP.1 y X₂)
    {d₀ : St Ac ⟶ rep SC}
    (βc : Rc.base ≫ d₀ ≅ D.toBase)
    (e₂ : t₂ ≫ sm (schemePower Fv.over (n + 1)).hom ≅ k.left ≫ D.toBase)
    (ei₂ : ∀ j : Fin (n + 1), (t₂ ≫ sm pr(Fv.over,n + 1,j)) ≫ sm Fv.over.hom ≅ k.left ≫ D.toBase)
    (mk : Fin (n+1) → (St Kc ⟶ rep Fv.over.left))
    (dt₂ : ∀ j, mk j ≫ sm Fv.over.hom ≅ ic ≫ d₀)
    (εc : ∀ j, y ≫ mk j ≅ t₂ ≫ sm pr(Fv.over,n + 1,j))
    (a₂ : ∀ j, X₂ ⟶ (dmStackDerivedPullback (mk j) (dm Fv.over.left) hKc).obj
      (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    (ha₂ : ∀ j, pullbackToDual hKc (dm Fv.over.left) (mk j) (PF.cotangentObject (dm Fv.over.left) bas) ≫
        complexDualMap (a₂ j) ≫ Θ₂.inv ≫
          ((biprod.inl : V₂ ⟶ V₂ ⊞ M₂) ≫ k₂.hom ≫ Ec.morphism) =
      (RelativeDmCotangentDescent (dm Fv.over.left) hKc bas hAc (sm Fv.over.hom) ic (mk j) d₀ (dt₂ j) PF
        Ec.presentation).val)
    (w : ∀ j : Fin (n+1), Z j ⟶
      (dmStackDerivedPullback (t ≫ sm pr(Fv.over,n+1,j)) (dm Fv.over.left) hP.1).obj
        (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    (hwl : w (Fin.last n) = z₀.hom ≫ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).map a₀ ≫
      ((dmDerivedPullbackCompIso ev₀ (x ≫ τ₀.left) (dm Fv.over.left) hC₀.1 hP.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP.1 ε₀).hom.app
          (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    (hwc : ∀ j : Fin n, w j.castSucc = (z j).hom ≫
      (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).map (a j) ≫
      ((dmDerivedPullbackCompIso (ev j) (x ≫ (τ j).left) (dm Fv.over.left) (hR j).1 hP.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP.1 (εr j)).hom.app
          (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    (g : St B.X ⟶ St P.X)
    (ε₁ : Cell(B.X,schemeStack (schemePower Fv.over (n + 1)).left; g.vcomp t,u))
    (ε₂ : Cell(B.X,schemeStack (schemePower Fv.over (n + 1)).left; g.vcomp t₂,u))
    (η₁ : ∀ j : Fin (n+1), Cell(B.X,schemeStack Fv.over.left; g.vcomp (t.vcomp (sm pr(Fv.over,n+1,j))),
      u.vcomp (sm pr(Fv.over,n+1,j))))
    (η₂ : ∀ j : Fin (n+1), Cell(B.X,schemeStack Fv.over.left; g.vcomp (t₂.vcomp (sm pr(Fv.over,n+1,j))),
      u.vcomp (sm pr(Fv.over,n+1,j))))
    (hZ₁ : IsIso (dualPullback hP.1 hB.1 g (⨁ Z)))
    (hZ₂ : IsIso (dualPullback hP.1 hB.1 g ((dmStackDerivedPullback y hKc hP.1).obj X₂)))
    (hΩ : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack (schemePower Fv.over (n + 1)).left).toSchPseudofunctor)) Ω)
    {δ : ℕ}
    (hcΩ : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison B.X).inv).obj
        (dmModulePullbackObj (dm (schemePower Fv.over (n + 1)).left) hB.1 u Ω)) δ)
    {Uw Y₀ : D[B.X]}
    {Aw : Fin (n+2) → D[B.X]}
    {opU : Uw ⟶ Uw}
    {opA : ∀ i, Aw i ⟶ Aw i}
    {opZ : ∀ j, ((dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB.1).obj ((dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n+1)).left)).obj ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY)))) ⟶ ((dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB.1).obj ((dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n+1)).left)).obj ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY))))}
    {rw : ∀ i, Uw ⟶ Aw i}
    {bw : ∀ j, Aw 0 ⟶ ((dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB.1).obj ((dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n+1)).left)).obj ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY))))}
    {cw : ∀ j, Aw j.succ ⟶ ((dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB.1).obj ((dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n+1)).left)).obj ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY))))}
    (weight : bigJFixed_weight_normalization Aw (fun j : Fin (n+1) => (dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB.1).obj ((dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n+1)).left)).obj ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).obj (complexDual BY)))) opU opA opZ rw bw cw)
    {Fs : Fin (n+2) → D[B.X]}
    (Pf : Retract Y₀ Uw)
    (Ps : ∀ i, Retract (Fs i) (Aw i))
    (hPf : bigJFixed_spectral_retract opU Pf)
    (hPs : ∀ i, bigJFixed_spectral_retract (opA i) (Ps i))
    (hQs : ∀ j, bigJFixed_spectral_retract (opZ j) ((Rt.map (dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n + 1)).left))).map (pull(u,(dm (schemePower Fv.over (n + 1)).left),hB.1))))
    (hbw : ∀ j, opA 0 ≫ bw j = bw j ≫ opZ j)
    (hcw : ∀ j, opA j.succ ≫ cw j = cw j ≫ opZ j)
    (ra : ∀ j : Fin (n+1), (pull(g,hP.1,hB.1)).obj (Z j) ≅ Fs j.succ)
    (rc : (pull(g,hP.1,hB.1)).obj ((dmStackDerivedPullback y hKc hP.1).obj X₂) ≅ Fs 0)
    (hqa : ∀ j, (pull(g,hP.1,hB.1)).map (w j) ≫
      (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Fv.over,n+1,j))) g (u.vcomp (sm pr(Fv.over,n+1,j)))
        (η₁ j) hP.1 (dm Fv.over.left) hB.1).hom.app _ ≫
      (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,j)) u (dm Fv.over.left) (dm (schemePower Fv.over (n + 1)).left)
        hB.1).hom.app _ = (ra j).hom ≫ (Ps j.succ).i ≫ cw j ≫ ((Rt.map (dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n + 1)).left))).map (pull(u,(dm (schemePower Fv.over (n + 1)).left),hB.1))).r)
    (hqc : ∀ j, (pull(g,hP.1,hB.1)).map ((dmStackDerivedPullback y hKc hP.1).map (a₂ j) ≫
        ((dmDerivedPullbackCompIso (mk j) y (dm Fv.over.left) hKc hP.1).symm ≪≫
          dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP.1 (εc j)).hom.app
            (complexDual (PF.cotangentObject (dm Fv.over.left) bas))) ≫
      (dmEtaleDerivedTriangleComparison (t₂.vcomp (sm pr(Fv.over,n+1,j))) g (u.vcomp (sm pr(Fv.over,n+1,j)))
        (η₂ j) hP.1 (dm Fv.over.left) hB.1).hom.app _ ≫
      (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,j)) u (dm Fv.over.left) (dm (schemePower Fv.over (n + 1)).left)
        hB.1).hom.app _ = rc.hom ≫ (Ps 0).i ≫ bw j ≫ ((Rt.map (dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n + 1)).left))).map (pull(u,(dm (schemePower Fv.over (n + 1)).left),hB.1))).r)
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0)
    {m₁ m₀ : ℕ}
    {Z₀ : StackOver SC}
    (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀)
    (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack SC) p₀.left hZ₀.1 hpt.1)
    (q : StackOver.Hom B D)
    (P₀ : RelativeDmCotangentPresentation q.left)
    (hq : q.left = g.vcomp k.left)
    (pB : StackOver.Hom B pt₀)
    (hf : pB.left = q.left.vcomp D.toBase)
    (FB : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack SC) pB.left hB.1 hpt.1)
    (HE : BehrendFantechiConeWitness hB hpt pB FB m₁ m₀)
    (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack SC)
      q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ FB.presentation))
    (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack SC).toSchPseudofunctor) ≅
      pB.left ≫ (𝟙 (schemeStack SC) : StackInGroupoids.Hom (schemeStack SC) (schemeStack SC)))
    (comp : F₀.IsBaseChangeCompatible FB f₀.left (𝟙 (schemeStack SC)) e₀)
    (H : RelativeDmCotangentPresentation B.toBase)
    {Is : Type*}
    (Bi : Fin ((n+1) + 1) → D[B.X])
    (Dp : ∀ i, BigJFixedBasedPiece (H.cotangentObject hB.1 (SDM SC).isAlgebraicStack) (Bi i))
    (Ft : BigJFixedBasedPiece (H.cotangentObject hB.1 (SDM SC).isAlgebraicStack) Uw)
    (sI : Is → ∀ Xt : D[B.X], Xt ⟶ Xt)
    (Lc : Fin (n+1) → Is → D[B.X])
    (res : ∀ i, Uw ⟶ Bi i)
    (pr : dmFiniteTypeProperStacks.IsProperStack B)
    (hser : bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack B) Bi (Dp 0)
      (fun jY => Dp jY.succ) Ft sI Lc res)
    (ι₀ : Is)
    (hs : ∀ {Xt Y : D[B.X]} (f : Xt ⟶ Y), sI ι₀ Xt ≫ f = f ≫ sI ι₀ Y)
    (hone : ∀ Xt : D[B.X], sI ι₀ Xt = 𝟙 Xt)
    (hm : Triangle.mk Ft.p Ft.t Ft.m ∈ distTriang _)
    {mc : ℕ}
    {βm : H₂(Fv)}
    (xc : StackOver.Hom B M(Fv,mc,βm))
    (bc : ∀ jY (s : I(B,Yv)),
      Cell(B.X,schemeStack Yv.scheme;xc.left.vcomp ev(Fv,mc,βm,iv,jY),s) →
        (Bi 0 ⟶ tg(Yv,hB,complexDual BY,s)))
    (horig : bigJFixed_series_origin hB PY φY iv xc bc H (Dp 0))
    (T₂ : PrestableTheory Fv mc βm)
    (μ₂ : T₂.CurveModel)
    {bA : ℤ}
    {Ab : StackOver SC}
    (hAb : SmoothAlgebraicStackOfDimension Ab bA)
    (dim : dD = bA + ((mc : ℤ) - 3))
    (vc : StackOver.Hom D Ab)
    (uc₂ : StackOver.Hom D T₂.base)
    (cart₂ : IsTwoCartesian vc.left uc₂.left Ab.toBase T₂.base.toBase)
    (sq : Nonempty (Cell(B.X,T₂.B;xc.left.vcomp T₂.p,q.left.vcomp uc₂.left)))
    (Jc : RelativeDmCotangentPresentation ((q.left : St B.X ⟶ St D.X) ≫ D.toBase))
    (Vc : StackCotangentTransitivityForComposite (q.left : St B.X ⟶ St D.X) D.toBase hB.1 hD.1
      (SDM SC).isAlgebraicStack P₀ Jc)
    (hJc : Jc.base = schemeStackSmoothAtlas _)
    (arm : bigJFixed_based_domain (Q := B) (B := Ab) hB.1 (SDM SC).isAlgebraicStack H hAb.1
      ((q.left : St B.X ⟶ St D.X) ≫ vc.left) (biproduct.desc fun jY : Fin (n+1) => (Dp jY.succ).m))
    {ιr : Type*}
    (rk : ιr → D[B.X] → ℤ)
    (laws : ∀ x, bigJFixed_amplitude_rank hB.1 (rk x))
    (detect : ∀ A : DifferentialStackModules B.X, Vec[B.X] A →
      (∀ x, rk x ((shiftFunctor D[B.X] (1 : ℤ)).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules B.X) 0).obj A)) = 0) → IsZero A)
    (tri : ∀ i, Triangle.mk (Dp i).p (Dp i).t (Dp i).m ∈ distTriang D[B.X])
    (uo : Ft.P ⟶ Ft.P)
    (hu : Ft.t ≫ uo = Ft.l ≫ Ft.t)
    (vi : ∀ i, (Dp i).P ⟶ (Dp i).P)
    (hvi : ∀ i, (Dp i).t ≫ vi i = (Dp i).l ≫ (Dp i).t)
    (hvm : ∀ i, vi i ≫ (Dp i).m = (Dp i).m)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules B.X) 0).map (Dp i).t))
    (hPt : PerfectAmplitudeComplex B.X hB.1 Ft.P)
    (hY : PerfectAmplitudeComplex B.X hB.1 (⨁ fun i => (Dp i).P))
    (hl : ∀ A ∈ (List.ofFn fun jY => Lc jY ι₀).reverse, ∃ M : DifferentialStackModules B.X,
      Vec[B.X] M ∧ Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (hL : ∀ A ∈ (List.ofFn fun jY => Lc jY ι₀).reverse, IsZero A)
    (kc : ℕ)
    {Xt : D[B.X]}
    (Pt' : Retract Xt Ft.P)
    (Yi : Fin ((n+1) + 1) → D[B.X])
    (Ti : ∀ i, Retract (Yi i) (Dp i).P)
    (hp : bigJFixed_spectral_retract ((fun v : Ft.P ⟶ Ft.P => v ≫ v)^[kc] (uo - sI ι₀ Ft.P)) Pt')
    (hti : ∀ i, bigJFixed_spectral_retract
      ((fun v : (Dp i).P ⟶ (Dp i).P => v ≫ v)^[kc] (vi i - sI ι₀ (Dp i).P)) (Ti i))
    (hr : ∀ x, rk x Xt = (((List.ofFn fun jY => Lc jY ι₀).reverse).map (rk x)).sum + rk x (⨁ Yi))
    (hT₀ : (Ti 0).r ≫ (Ti 0).i = 𝟙 (Dp 0).P)
    (xU : Uw ⟶ Uw)
    (hψl : complexDualMap xU ≫ Ft.ψ = Ft.ψ ≫ Ft.l)
    (hpl : Ft.p ≫ Ft.l = Ft.p)
    (hum : uo ≫ Ft.m = Ft.m)
    (hPf₀ : bigJFixed_spectral_retract (xU - sI ι₀ Uw) Pf)
    (jY : (⨁ Yi) ⊞ (pull(g,hP.1,hB.1)).obj (((dmStackDerivedPullback x hT.1 hP.1).obj
        ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj M₀ ⊞
          ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (N j)) ⊞
        (dmStackDerivedPullback y hKc hP.1).obj M₂)) ≅ ⨁ fun i => (Dp i).P)
    (hjl : biprod.inl ≫ jY.hom = biproduct.map fun i => (Ti i).i)
    {Af : D[B.X]}
    (eA : Af ≅ DerivedCategory.Q.obj FB.resolution)
    {αf : Af ⟶ complexDual Y₀}
    {δf : Xt ⟶ Af⟦(1 : ℤ)⟧}
    (fix : Triangle.mk αf (complexDualMap Pf.r ≫ (Ft.ψ ≫ Ft.t) ≫ Pt'.r) δf ∈ distTriang _)
    (φf : Af ⟶ H.cotangentObject hB.1 (SDM SC).isAlgebraicStack)
    (hφ₁ : αf ≫ complexDualMap Pf.r ≫ Ft.ψ = φf ≫ Ft.p)
    (hφ₂ : δf ≫ φf⟦(1 : ℤ)⟧' = Pt'.i ≫ Ft.m)
    (hf₀ : IsIso ((homologyFunctor _ 0).map φf))
    (hf₁ : Epi ((homologyFunctor _ (-1)).map φf))
    (hz : IsZero ((homologyFunctor _ 1).obj (DerivedCategory.Q.obj FB.resolution)))
    (emb : Fin (n+1) → Fin mc)
    (ηk : ∀ k : Fin (n+1), Cell(B.X,schemeStack Yv.scheme;xc.left.vcomp ev(Fv,mc,βm,iv,emb k),
      (u ≫ sm Jn.left) ≫ sm pr(Yv.over,n+1,k)))
    (hbk : ∀ k, rw 0 ≫ bw k = res 0 ≫ bc (emb k) _ (ηk k) ≫
      ((dmDerivedPullbackCompIso (sm pr(Yv.over,(n+1),k)) (u ≫ sm Jn.left) (dm Yv.over.left) (dm (schemePower Yv.over (n+1)).left) hB.1).app (complexDual BY) ≪≫
        (dmDerivedPullbackCompIso (sm Jn.left) u (dm (schemePower Yv.over (n+1)).left) (dm (schemePower Fv.over (n+1)).left) hB.1).app ((dmStackDerivedPullback (sm pr(Yv.over,(n+1),k)) (dm Yv.over.left) (dm (schemePower Yv.over (n+1)).left)).obj (complexDual BY)) ≪≫
        ((dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB.1).mapIso (((dmDerivedPullbackCompIso (sm iv.left) (sm pr(Fv.over,(n+1),k)) (dm Yv.over.left) (dm Fv.over.left) (dm (schemePower Fv.over (n+1)).left)).app (complexDual BY)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower Fv.over (n+1)).left ⟶ rep Yv.over.left => (dmStackDerivedPullback c (dm Yv.over.left) (dm (schemePower Fv.over (n+1)).left)).obj (complexDual BY)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Yv.over,(n+1),k)) (sm Jn.left) (dm Yv.over.left) (dm (schemePower Yv.over (n+1)).left) (dm (schemePower Fv.over (n+1)).left)).app (complexDual BY))).symm).hom)
    (heT : eT.hom = dualPullback (dm Yv.over.left) (dm Fv.over.left) (sm iv.left) BY ≫
      complexDualMap ((dmStackDerivedPullback (sm iv.left) (dm Yv.over.left) (dm Fv.over.left)).map φY.inv)) :
    BigJAssembly.DiagonalNormalization hP hB hD k G (Z := schemePower Fv.over (n + 1)) δ bas g u
      (sm (schemePower Fv.over (n + 1)).hom) t t₂ hpt m₁ m₀ hZ₀ p₀ f₀ F₀ := by
  have glue {Uo A₁ A₂ S₁ T₁ : D[B.X]} {Zo : Fin (n+1) → D[B.X]} (l₁ : Uo ⟶ S₁) (l₂ : Uo ⟶ T₁)
      (r₁ : Uo ⟶ A₁) (r₂ : Uo ⟶ A₂) (b₁ : ∀ k, A₁ ⟶ Zo k) (b₂ : ∀ k, A₂ ⟶ Zo k) {T₂ : D[B.X]} (e : ⨁ Zo ⟶ T₂)
      (h : ∀ k, r₁ ≫ b₁ k = r₂ ≫ b₂ k) :
      biprod.lift l₁ r₁ ≫ biprod.snd ≫ biproduct.lift b₁ ≫ e =
        biprod.lift l₂ r₂ ≫ biprod.snd ≫ biproduct.lift b₂ ≫ e := by
    rw [biprod.lift_snd_assoc,biprod.lift_snd_assoc,← Category.assoc r₁,← Category.assoc r₂]
    refine congrArg (fun q => q ≫ e) (biproduct.hom_ext _ _ fun k => ?_)
    rw [Category.assoc,Category.assoc,biproduct.lift_π,biproduct.lift_π]
    exact h k
  obtain ⟨Ψ,src,hsv⟩ := Stack.bigJFixed_source_meet hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀ (((dmStackDerivedPullback x hT.1 hP.1).obj
        ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj M₀ ⊞
          ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (N j)) ⊞
        (dmStackDerivedPullback y hKc hP.1).obj M₂)) Pf hq pB hf FB HE Tr e₀ comp H Bi Dp Ft sI Lc res pr hser ι₀ hs hone hm PY φY iv xc bc horig T₂ μ₂ hAb dim vc uc₂ cart₂ sq Jc Vc hJc arm rk laws detect tri uo hu vi hvi hvm hH hPt hY hl hL kc Pt' Yi Ti hp hti hr hT₀ xU hψl hpl hum hPf₀ jY hjl eA fix φf hφ₁ hφ₂ hf₀ hf₁ hz
  obtain ⟨lp,hlp,pT,ρ,hpT,hρ,σ₁,σ₂,hσ₁,hσ₂,hnode⟩ := bigJFixed_power_node_retract Yv.over Fv.over iv PY PF ci Pc hPc hBY φY hKF eT Rt hRti hRtr (n+1) Jn hk LY LF cJ hKx φX φ hB.1 u
  refine bigJFixed_ordered_diagonal th hP hB hD k G h k₂ Fv.over PF LF t t₂ e ei φ hKF k₀ Θ₀ ev₀ dt₀ a₀ h₀ ε₀ β₀ Z z₀ c₀ hc₀ kk Θ ev dt a ha εr β z c hc Θ₂ c₂ hc₂ βc e₂ ei₂ mk dt₂ εc a₂ ha₂ pT hpT w hwl hwc g u ε₁ ε₂ η₁ η₂ hZ₁ hZ₂ bas hΩ hcΩ (dm (schemePower Yv.over (n+1)).left) (sm Jn.left) cJ LY φX lp hlp hKx weight Pf Ps (fun j => ((Rt.map (dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left) (dm (schemePower Fv.over (n + 1)).left))).map (pull(u,(dm (schemePower Fv.over (n + 1)).left),hB.1)))) hPf hPs hQs hbw hcw σ₁ σ₂ hσ₂ ?_ ra rc hqa hqc hpt hZ₀ p₀ f₀ F₀ q P₀ Ψ src ?_
  · exact fun N₁ h₁ h₂ => hnode N₁ h₁ h₂
  · intro c₃
    refine (congrArg (fun q => _ ≫ complexDualMap q ≫ Ψ) (glue _ (biproduct.lift (f := fun j : Fin (n+1) => Bi j.succ) fun j => res j.succ) _ _ bw _ σ₁.inv hbk)).trans ?_
    exact bigJFixed_ordered_amb Yv.over Fv.over iv PY hBY φY eT heT (n+1) Jn hk LY φX hB.1 u ρ hρ σ₁ hσ₁ hD.1 q.left P₀ Ψ res (fun k => bc (emb k) _ (ηk k)) (fun k d c dt => hsv (emb k) _ (ηk k) d c dt) c₃

end HodgeAtoms
