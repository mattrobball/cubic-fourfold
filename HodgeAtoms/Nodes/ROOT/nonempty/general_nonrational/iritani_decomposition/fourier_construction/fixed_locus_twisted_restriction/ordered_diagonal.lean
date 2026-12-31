module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_side_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_diagonal
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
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
local notation "dtri(" hY "," hM "," hN "," t "," g "," c ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN c

set_option cleanup.letToHave false in
/-- The diagonal normalization on the actual product. The product theory is
the sum of the theories of the arms and of the centre. When the values of
the pulled back sections at the marks are the maps of the normalization of
the ordered curve, the node is the pulled back tangent complex of the power
in its coordinates, and the source comparison holds, the relative theory of
the ordered part satisfies the diagonal normalization. -/
theorem bigJFixed_ordered_diagonal
    {C₀ : StackOver SC} {n : ℕ} {R : Fin n → StackOver SC}
    {hC₀ : IsSeparatedDMFiniteType C₀} {hR : ∀ j, IsSeparatedDMFiniteType (R j)}
    {A₀ : StackOver SC} {l₀ : ℤ} {hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀}
    {i₀ : StackOver.Hom C₀ A₀}
    {E₀ : RelativePerfectObstructionTheory i₀.left hC₀.1 hA₀.1}
    {A : Fin n → StackOver SC} {l : Fin n → ℤ}
    {hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j)}
    {i : ∀ j, StackOver.Hom (R j) (A j)}
    {E : ∀ j, RelativePerfectObstructionTheory (i j).left (hR j).1 (hA j).1}
    {ρ₁ ρ₀ : ℕ} {s₁ s₀ : Fin n → ℕ}
    {T : StackOver SC} {hT : IsSeparatedDMFiniteType T}
    {τ₀ : StackOver.Hom T C₀} {τ : ∀ j, StackOver.Hom T (R j)}
    {U : Σ d : ℤ, rationalChowGroup T.X d}
    (th : BigJProductTheory hC₀ hR hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hT τ₀ τ U)
    -- the sum with the theory of the centre
    {P B D : StackOver SC} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {dD : ℤ} (hD : SmoothAlgebraicStackOfDimension D dD) {Kc Ac : StackInGroupoids.{0}}
    {hKc : IsDeligneMumford Kc} {hAc : IsAlgebraicStack Ac}
    (k : StackOver.Hom P D) {ic : St Kc ⟶ St Ac}
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    {Ec : RelativePerfectObstructionTheory ic hKc hAc}
    {x : St P.X ⟶ St T.toOver.left} {y : St P.X ⟶ St Kc}
    {L : TheorySummand th.G G x} {Rc : TheorySummand Ec G y} (h : L.IsSum Rc)
    {V₂ M₂ : D[Kc]} (k₂ : V₂ ⊞ M₂ ≅ Q.obj Ec.resolution)
    -- the target, its power and the evaluation on the product
    (Y : Over SC) [Smooth Y.hom]
    (PY : RelativeDmCotangentPresentation (sm Y.hom))
    (Lp : RelativeDmCotangentPresentation (sm (schemePower Y (n + 1)).hom))
    (t t₂ : St P.X ⟶ rep (schemePower Y (n + 1)).left)
    (e : t ≫ sm (schemePower Y (n + 1)).hom ≅ k.left ≫ D.toBase)
    (ei : ∀ j : Fin (n + 1), (t ≫ sm pr(Y,n + 1,j)) ≫ sm Y.hom ≅ k.left ≫ D.toBase)
    {Ω : DifferentialStackModules (schemeStack (schemePower Y (n + 1)).left)}
    (φ : ((deg((schemeStack (schemePower Y (n + 1)).left),0)).obj Ω) ≅ Lp.cotangentObject (dm (schemePower Y (n + 1)).left) bas)
    (hU : IsBundleComplex (PY.cotangentObject (dm Y.left) bas))
    -- the seed: its split, its dual and its evaluation identity
    {V₀ M₀ X₀ : D[C₀.toOver.left]} (k₀ : V₀ ⊞ M₀ ≅ Q.obj E₀.resolution)
    (Θ₀ : V₀ ≅ complexDual X₀) (ev₀ : St C₀.toOver.left ⟶ rep Y.left)
    (dt₀ : ev₀ ≫ sm Y.hom ≅ i₀.left ≫ A₀.toBase)
    (a₀ : X₀ ⟶ (dmStackDerivedPullback ev₀ (dm Y.left) hC₀.1).obj (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (h₀ : pullbackToDual hC₀.1 (dm Y.left) ev₀ (PY.cotangentObject (dm Y.left) bas) ≫ complexDualMap a₀ ≫ Θ₀.inv ≫
        ((biprod.inl : V₀ ⟶ V₀ ⊞ M₀) ≫ k₀.hom ≫ E₀.morphism) =
      (RelativeDmCotangentDescent (dm Y.left) hC₀.1 bas hA₀.1 (sm Y.hom) i₀.left ev₀
          A₀.toBase dt₀ PY E₀.presentation).val)
    (ε₀ : (x ≫ τ₀.left) ≫ ev₀ ≅ t ≫ sm pr(Y,n + 1,Fin.last n))
    (β₀ : (L.base ≫ th.seed.base) ≫ A₀.toBase ≅ D.toBase)
    (Z : Fin (n+1) → D[P.X])
    (z₀ : Z (Fin.last n) ≅ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).obj X₀)
    (c₀ : (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).obj (complexDual X₀) ≅
      complexDual ((dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).obj X₀))
    (hc₀ : c₀.hom = dualPullback hC₀.1 hP.1 (x ≫ τ₀.left) X₀)
    -- the arms: their splits, duals and evaluation identities
    {V N X : ∀ j, D[(R j).toOver.left]} (kk : ∀ j, V j ⊞ N j ≅ Q.obj (E j).resolution)
    (Θ : ∀ j, V j ≅ complexDual (X j)) (ev : ∀ j, St (R j).toOver.left ⟶ rep Y.left)
    (dt : ∀ j, ev j ≫ sm Y.hom ≅ (i j).left ≫ (A j).toBase)
    (a : ∀ j, X j ⟶ (dmStackDerivedPullback (ev j) (dm Y.left) (hR j).1).obj (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (ha : ∀ j, pullbackToDual (hR j).1 (dm Y.left) (ev j) (PY.cotangentObject (dm Y.left) bas) ≫ complexDualMap (a j) ≫
        (Θ j).inv ≫ ((biprod.inl : V j ⟶ V j ⊞ N j) ≫ (kk j).hom ≫ (E j).morphism) =
      (RelativeDmCotangentDescent (dm Y.left) (hR j).1 bas (hA j).1 (sm Y.hom) (i j).left
          (ev j) (A j).toBase (dt j) PY (E j).presentation).val)
    (εr : ∀ j : Fin n, (x ≫ (τ j).left) ≫ ev j ≅ t ≫ sm pr(Y,n + 1,j.castSucc))
    (β : ∀ j, (L.base ≫ (th.arm j).base) ≫ (A j).toBase ≅ D.toBase)
    (z : ∀ j : Fin n, Z j.castSucc ≅ (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).obj (X j))
    (c : ∀ j, (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).obj (complexDual (X j)) ≅
      complexDual ((dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).obj (X j)))
    (hc : ∀ j, (c j).hom = dualPullback (hR j).1 hP.1 (x ≫ (τ j).left) (X j))
    -- the centre: its sections and its evaluations at the marked points
    {X₂ : D[Kc]} (Θ₂ : V₂ ≅ complexDual X₂)
    (c₂ : (dmStackDerivedPullback y hKc hP.1).obj (complexDual X₂) ≅
      complexDual ((dmStackDerivedPullback y hKc hP.1).obj X₂))
    (hc₂ : c₂.hom = dualPullback hKc hP.1 y X₂)
    {d₀ : St Ac ⟶ rep SC} (βc : Rc.base ≫ d₀ ≅ D.toBase)
    (e₂ : t₂ ≫ sm (schemePower Y (n + 1)).hom ≅ k.left ≫ D.toBase)
    (ei₂ : ∀ j : Fin (n + 1), (t₂ ≫ sm pr(Y,n + 1,j)) ≫ sm Y.hom ≅ k.left ≫ D.toBase)
    (mk : Fin (n+1) → (St Kc ⟶ rep Y.left)) (dt₂ : ∀ j, mk j ≫ sm Y.hom ≅ ic ≫ d₀)
    (εc : ∀ j, y ≫ mk j ≅ t₂ ≫ sm pr(Y,n + 1,j))
    (a₂ : ∀ j, X₂ ⟶ (dmStackDerivedPullback (mk j) (dm Y.left) hKc).obj
      (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (ha₂ : ∀ j, pullbackToDual hKc (dm Y.left) (mk j) (PY.cotangentObject (dm Y.left) bas) ≫
        complexDualMap (a₂ j) ≫ Θ₂.inv ≫
          ((biprod.inl : V₂ ⟶ V₂ ⊞ M₂) ≫ k₂.hom ≫ Ec.morphism) =
      (RelativeDmCotangentDescent (dm Y.left) hKc bas hAc (sm Y.hom) ic (mk j) d₀ (dt₂ j) PY
        Ec.presentation).val)
    -- the coordinates of the dual of the cotangent object of the power
    (pT : ∀ j : Fin (n+1), complexDual ((deg((schemeStack (schemePower Y (n + 1)).left),0)).obj Ω) ⟶
      (dmStackDerivedPullback (sm pr(Y,n+1,j)) (dm Y.left) (dm (schemePower Y (n + 1)).left)).obj
        (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (hpT : ∀ j, pT j ≫ dualPullback (dm Y.left) (dm (schemePower Y (n + 1)).left) (sm pr(Y,n+1,j))
        (PY.cotangentObject (dm Y.left) bas) =
      complexDualMap ((RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y (n + 1)).left) bas bas
        (sm Y.hom) (sm (schemePower Y (n + 1)).hom) (sm pr(Y,n+1,j)) (𝟙 _)
        (bigJFixed_cotan_cell pr(Y,n+1,j) Y.hom (schemePower Y (n + 1)).hom
          (WidePullback.π_arrow _ _)).some PY Lp).val ≫ φ.inv))
    -- the sections of the arms on the product
    (w : ∀ j : Fin (n+1), Z j ⟶
      (dmStackDerivedPullback (t ≫ sm pr(Y,n+1,j)) (dm Y.left) hP.1).obj
        (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (hwl : w (Fin.last n) = z₀.hom ≫ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP.1).map a₀ ≫
      ((dmDerivedPullbackCompIso ev₀ (x ≫ τ₀.left) (dm Y.left) hC₀.1 hP.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Y.left) hP.1 ε₀).hom.app
          (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (hwc : ∀ j : Fin n, w j.castSucc = (z j).hom ≫
      (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP.1).map (a j) ≫
      ((dmDerivedPullbackCompIso (ev j) (x ≫ (τ j).left) (dm Y.left) (hR j).1 hP.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Y.left) hP.1 (εr j)).hom.app
          (complexDual (PY.cotangentObject (dm Y.left) bas)))
    -- the ordered part and its coordinates
    (g : St B.X ⟶ St P.X)
    (u : St B.X ⟶ rep (schemePower Y (n + 1)).left)
    (ε₁ : Cell(B.X,schemeStack (schemePower Y (n + 1)).left; g.vcomp t,u))
    (ε₂ : Cell(B.X,schemeStack (schemePower Y (n + 1)).left; g.vcomp t₂,u))
    (η₁ : ∀ j : Fin (n+1), Cell(B.X,schemeStack Y.left; g.vcomp (t.vcomp (sm pr(Y,n+1,j))),
      u.vcomp (sm pr(Y,n+1,j))))
    (η₂ : ∀ j : Fin (n+1), Cell(B.X,schemeStack Y.left; g.vcomp (t₂.vcomp (sm pr(Y,n+1,j))),
      u.vcomp (sm pr(Y,n+1,j))))
    (hZ₁ : IsIso (dualPullback hP.1 hB.1 g (⨁ Z)))
    (hZ₂ : IsIso (dualPullback hP.1 hB.1 g ((dmStackDerivedPullback y hKc hP.1).obj X₂)))
    -- the target of the marks, the inclusion of its power and the section of the cotangent map
    (hS : IsAlgebraicStack (schemeStack SC))
    (hΩ : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack (schemePower Y (n + 1)).left).toSchPseudofunctor)) Ω)
    {δ : ℕ} (hcΩ : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison B.X).inv).obj
        (dmModulePullbackObj (dm (schemePower Y (n + 1)).left) hB.1 u Ω)) δ)
    {Xs : StackInGroupoids.{0}} (hXs : IsDeligneMumford Xs) {xs : St Xs ⟶ rep SC}
    (jp : rep (schemePower Y (n + 1)).left ⟶ St Xs)
    (ex : Cell(schemeStack (schemePower Y (n + 1)).left, schemeStack SC; jp.vcomp xs,
      (sm (schemePower Y (n + 1)).hom).vcomp (𝟙 (rep SC))))
    (AX : RelativeDmCotangentPresentation xs) {Kx : D[Xs]} (φX : Kx ≅ AX.cotangentObject hXs hS)
    (lp : (deg((schemeStack (schemePower Y (n + 1)).left),0)).obj Ω ⟶
      (pull(jp,hXs,(dm (schemePower Y (n + 1)).left))).obj Kx)
    (hlp : lp ≫ (pull(jp,hXs,(dm (schemePower Y (n + 1)).left))).map φX.hom ≫
      (RelativeDmCotangentDescent hXs (dm (schemePower Y (n + 1)).left) hS hS xs
        (sm (schemePower Y (n + 1)).hom) jp (𝟙 (rep SC)) ex AX Lp).val = φ.hom)
    (hKx : IsBundleComplex Kx)
    -- the normalization of the sections on the ordered part
    {Uw Y₀ : D[B.X]} {Aw : Fin (n+2) → D[B.X]} {Zs : Fin (n+1) → D[B.X]}
    {opU : Uw ⟶ Uw} {opA : ∀ i, Aw i ⟶ Aw i} {opZ : ∀ j, Zs j ⟶ Zs j}
    {rw : ∀ i, Uw ⟶ Aw i} {bw : ∀ j, Aw 0 ⟶ Zs j} {cw : ∀ j, Aw j.succ ⟶ Zs j}
    (weight : bigJFixed_weight_normalization Aw Zs opU opA opZ rw bw cw)
    {Fs : Fin (n+2) → D[B.X]}
    (Pf : Retract Y₀ Uw) (Ps : ∀ i, Retract (Fs i) (Aw i))
    (Qs : ∀ j : Fin (n+1), Retract ((pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).obj
      ((dmStackDerivedPullback (sm pr(Y,n+1,j)) (dm Y.left) (dm (schemePower Y (n + 1)).left)).obj
        (complexDual (PY.cotangentObject (dm Y.left) bas)))) (Zs j))
    (hPf : bigJFixed_spectral_retract opU Pf)
    (hPs : ∀ i, bigJFixed_spectral_retract (opA i) (Ps i))
    (hQs : ∀ j, bigJFixed_spectral_retract (opZ j) (Qs j))
    (hbw : ∀ j, opA 0 ≫ bw j = bw j ≫ opZ j)
    (hcw : ∀ j, opA j.succ ≫ cw j = cw j ≫ opZ j)
    -- the node: the pulled back tangent complexes in the coordinates of the power
    (σx : (pull((u.vcomp jp),hXs,hB.1)).obj (complexDual Kx) ≅ ⨁ Zs)
    (σ : (pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).obj
        (complexDual ((deg((schemeStack (schemePower Y (n + 1)).left),0)).obj Ω)) ≅
      ⨁ fun j : Fin (n+1) => (pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).obj
        ((dmStackDerivedPullback (sm pr(Y,n+1,j)) (dm Y.left) (dm (schemePower Y (n + 1)).left)).obj
          (complexDual (PY.cotangentObject (dm Y.left) bas))))
    (hσ : ∀ j, σ.hom ≫ biproduct.π _ j =
      (pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).map (pT j))
    (node : ∀ N₁ : Retract
        ((pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).obj
          (complexDual ((deg((schemeStack (schemePower Y (n + 1)).left),0)).obj Ω)))
        ((pull((u.vcomp jp),hXs,hB.1)).obj (complexDual Kx)),
      N₁.r = (dmDerivedPullbackCompIso jp u hXs (dm (schemePower Y (n + 1)).left) hB.1).hom.app
            (complexDual Kx) ≫
          (pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).map
            (dualPullback hXs (dm (schemePower Y (n + 1)).left) jp Kx ≫ complexDualMap lp) →
      N₁.i ≫ (dmDerivedPullbackCompIso jp u hXs (dm (schemePower Y (n + 1)).left) hB.1).hom.app
            (complexDual Kx) ≫
          (pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).map
            (dualPullback hXs (dm (schemePower Y (n + 1)).left) jp Kx) =
        (pull(u,(dm (schemePower Y (n + 1)).left),hB.1)).map (complexDualMap
          ((pull(jp,hXs,(dm (schemePower Y (n + 1)).left))).map φX.hom ≫
          (RelativeDmCotangentDescent hXs (dm (schemePower Y (n + 1)).left) hS hS xs
            (sm (schemePower Y (n + 1)).hom) jp (𝟙 (rep SC)) ex AX Lp).val ≫ φ.inv)) →
      (N₁.r ≫ σ.hom = σx.hom ≫ biproduct.map (fun j => (Qs j).r)) ∧
      N₁.i ≫ σx.hom = σ.hom ≫ biproduct.map (fun j => (Qs j).i))
    -- the values of the pulled back sections at the marks are the maps of the normalization
    (ra : ∀ j : Fin (n+1), (pull(g,hP.1,hB.1)).obj (Z j) ≅ Fs j.succ)
    (rc : (pull(g,hP.1,hB.1)).obj ((dmStackDerivedPullback y hKc hP.1).obj X₂) ≅ Fs 0)
    (hqa : ∀ j, (pull(g,hP.1,hB.1)).map (w j) ≫
      (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Y,n+1,j))) g (u.vcomp (sm pr(Y,n+1,j)))
        (η₁ j) hP.1 (dm Y.left) hB.1).hom.app _ ≫
      (dmDerivedPullbackCompIso (sm pr(Y,n+1,j)) u (dm Y.left) (dm (schemePower Y (n + 1)).left)
        hB.1).hom.app _ = (ra j).hom ≫ (Ps j.succ).i ≫ cw j ≫ (Qs j).r)
    (hqc : ∀ j, (pull(g,hP.1,hB.1)).map ((dmStackDerivedPullback y hKc hP.1).map (a₂ j) ≫
        ((dmDerivedPullbackCompIso (mk j) y (dm Y.left) hKc hP.1).symm ≪≫
          dmEtaleDerivedTwoMorphism (dm Y.left) hP.1 (εc j)).hom.app
            (complexDual (PY.cotangentObject (dm Y.left) bas))) ≫
      (dmEtaleDerivedTriangleComparison (t₂.vcomp (sm pr(Y,n+1,j))) g (u.vcomp (sm pr(Y,n+1,j)))
        (η₂ j) hP.1 (dm Y.left) hB.1).hom.app _ ≫
      (dmDerivedPullbackCompIso (sm pr(Y,n+1,j)) u (dm Y.left) (dm (schemePower Y (n + 1)).left)
        hB.1).hom.app _ = rc.hom ≫ (Ps 0).i ≫ bw j ≫ (Qs j).r)
    -- the fixed absolute theory and the source comparison
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0) {m₁ m₀ : ℕ}
    {Z₀ : StackOver SC} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory (X := Z₀.X) (Y := schemeStack SC) p₀.left hZ₀.1 hpt.1)
    (q : StackOver.Hom B D) (P₀ : RelativeDmCotangentPresentation q.left)
    (ψ : complexDual Uw ⟶ P₀.cotangentObject hB.1 hD.1)
    (src : BigJAssembly.SourceNormalization hP hB hD k g hpt hZ₀ p₀ f₀ F₀ m₁ m₀ q P₀
      ((dmStackDerivedPullback x hT.1 hP.1).obj
        ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj M₀ ⊞
          ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (N j)) ⊞
        (dmStackDerivedPullback y hKc hP.1).obj M₂) Pf ψ)
    (amb : ∀ c₃ : Cell(B.X, schemeStack SC; (u.vcomp jp).vcomp xs,
        q.left.vcomp ((D.toBase : StackInGroupoids.Hom D.X (schemeStack SC)).vcomp (𝟙 (rep SC)))),
      pullbackToDual hB.1 hXs (u.vcomp jp) Kx ≫
          complexDualMap (biprod.lift (biproduct.lift (f := fun j : Fin (n+1) => Aw j.succ)
            (fun j => rw j.succ)) (rw 0) ≫ biprod.snd ≫ biproduct.lift bw ≫ σx.inv) ≫ ψ =
        (pull((u.vcomp jp),hXs,hB.1)).map φX.hom ≫
          (RelativeDmCotangentDescent hXs hB.1 hS hD.1 xs q.left (u.vcomp jp)
            ((D.toBase : StackInGroupoids.Hom D.X (schemeStack SC)).vcomp (𝟙 (rep SC))) c₃ AX P₀).val) :
    BigJAssembly.DiagonalNormalization hP hB hD k G (Z := schemePower Y (n + 1)) δ hS g u
      (sm (schemePower Y (n + 1)).hom) t t₂ hpt m₁ m₀ hZ₀ p₀ f₀ F₀ := by
  obtain ⟨E₁,E₂,φ₁,φ₂,i₃,hi₃,X₁,Θ₁,v₁,hΘ₁,X₃,Θ₃,v₂,hΘ₃,i₁,hi₁,i₂,hi₂⟩ :=
    bigJFixed_ordered_side_sections th h k₂ Y PY Lp t t₂ D.toBase e ei φ hU k₀ Θ₀ ev₀ dt₀ a₀ h₀ ε₀ β₀
      Z z₀ c₀ hc₀ kk Θ ev dt a ha εr β z c hc Θ₂ c₂ hc₂ βc e₂ ei₂ mk dt₂ εc a₂ ha₂ pT hpT w hwl hwc
      hB.1 g u ε₁ ε₂ η₁ η₂ hZ₁ hZ₂ σ hσ ra rc (fun j => (Ps j.succ).i ≫ cw j ≫ (Qs j).r)
      (fun j => (Ps 0).i ≫ bw j ≫ (Qs j).r) hqa hqc
  exact Stack.bigJFixed_source_diagonal hP hB hD k G hS g u _ t t₂ hpt hZ₀ p₀ f₀ F₀ q P₀ i₃ hi₃
    ε₁ ε₂ e e₂ Lp hΩ φ hcΩ Θ₁ v₁ hΘ₁ Θ₃ v₂ hΘ₃ hXs jp ex AX φX lp hlp hKx weight Pf Ps Qs
    hPf hPs hQs hbw hcw σx σ node ψ src i₁ hi₁ i₂ hi₂ amb

end HodgeAtoms
