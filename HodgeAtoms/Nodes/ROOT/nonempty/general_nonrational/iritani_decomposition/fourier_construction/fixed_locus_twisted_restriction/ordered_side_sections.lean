module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_product_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_value_pull
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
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
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "dtri(" hY "," hM "," hN "," t "," g "," c ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN c

private theorem sumIso {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
    [HasFiniteBiproducts C] [HasFiniteBiproducts E] (F : C ⥤ E) [F.Additive] {n : ℕ}
    (Z : Fin n → C) (V : Fin n → E) (r : ∀ j, F.obj (Z j) ≅ V j) :
    ∃ e : F.obj (⨁ Z) ≅ ⨁ V, ∀ j, e.hom ≫ biproduct.π V j = F.map (biproduct.π Z j) ≫ (r j).hom :=
  ⟨F.mapBiproduct Z ≪≫ biproduct.mapIso r, fun j => by
    rw [Iso.trans_hom, biproduct.mapIso_hom, Category.assoc, biproduct.map_π,
      Functor.mapBiproduct_hom]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (r j).hom) (biproduct.lift_π _ j))⟩

private theorem liftCoord {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {n : ℕ}
    {A N : C} {V : Fin n → C} (σ : N ≅ ⨁ V) (q : ∀ j, A ⟶ V j) (j : Fin n) :
    (biproduct.lift q ≫ σ.inv) ≫ σ.hom ≫ biproduct.π V j = q j := by
  simp

private theorem pushCoord {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E) {A Z B : C}
    {S V K N : E} {p : A ⟶ Z} {w : Z ⟶ B} {t : F.obj B ⟶ K} {e : F.obj A ⟶ S} {v : S ⟶ N}
    {s : N ⟶ K} {r : F.obj Z ⟶ V} {π : S ⟶ V} {q : V ⟶ K} (hv : v ≫ s = π ≫ q)
    (he : e ≫ π = F.map p ≫ r) (hq : F.map w ≫ t = r ≫ q) :
    F.map (p ≫ w) ≫ t = e ≫ v ≫ s := by
  rw [hv, reassoc_of% he, ← hq, F.map_comp, Category.assoc]

set_option cleanup.letToHave false in
/-- The two sides of the cut on the actual product, pulled back to the
ordered part. The product theory splits as the arm sections, the centre
sections and the moving rest; the dual evaluations of both sections at the
power of the target become, on the ordered part, the duals of the maps with
the prescribed coordinates. -/
theorem bigJFixed_ordered_side_sections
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
    {P D Kc Ac : StackInGroupoids.{0}} {hP : IsDeligneMumford P} {hD : IsAlgebraicStack D}
    {hKc : IsDeligneMumford Kc} {hAc : IsAlgebraicStack Ac}
    {k : St P ⟶ St D} {ic : St Kc ⟶ St Ac}
    {G : RelativePerfectObstructionTheory k hP hD}
    {Ec : RelativePerfectObstructionTheory ic hKc hAc}
    {x : St P ⟶ St T.toOver.left} {y : St P ⟶ St Kc}
    {L : TheorySummand th.G G x} {Rc : TheorySummand Ec G y} (h : L.IsSum Rc)
    {V₂ M₂ : D[Kc]} (k₂ : V₂ ⊞ M₂ ≅ Q.obj Ec.resolution)
    -- the target, its power and the evaluation on the product
    (Y : Over SC) [Smooth Y.hom]
    (PY : RelativeDmCotangentPresentation (sm Y.hom))
    (Lp : RelativeDmCotangentPresentation (sm (schemePower Y (n + 1)).hom))
    (t t₂ : St P ⟶ rep (schemePower Y (n + 1)).left) (b : St D ⟶ rep SC)
    (e : t ≫ sm (schemePower Y (n + 1)).hom ≅ k ≫ b)
    (ei : ∀ j : Fin (n + 1), (t ≫ sm pr(Y,n + 1,j)) ≫ sm Y.hom ≅ k ≫ b)
    {Kb : D[schemeStack (schemePower Y (n + 1)).left]}
    (φ : Kb ≅ Lp.cotangentObject (dm (schemePower Y (n + 1)).left) bas)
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
    (β₀ : (L.base ≫ th.seed.base) ≫ A₀.toBase ≅ b)
    (Z : Fin (n+1) → D[P])
    (z₀ : Z (Fin.last n) ≅ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).obj X₀)
    (c₀ : (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).obj (complexDual X₀) ≅
      complexDual ((dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).obj X₀))
    (hc₀ : c₀.hom = dualPullback hC₀.1 hP (x ≫ τ₀.left) X₀)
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
    (β : ∀ j, (L.base ≫ (th.arm j).base) ≫ (A j).toBase ≅ b)
    (z : ∀ j : Fin n, Z j.castSucc ≅ (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).obj (X j))
    (c : ∀ j, (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).obj (complexDual (X j)) ≅
      complexDual ((dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).obj (X j)))
    (hc : ∀ j, (c j).hom = dualPullback (hR j).1 hP (x ≫ (τ j).left) (X j))
    -- the centre: its sections and its evaluations at the marked points
    {X₂ : D[Kc]} (Θ₂ : V₂ ≅ complexDual X₂)
    (c₂ : (dmStackDerivedPullback y hKc hP).obj (complexDual X₂) ≅
      complexDual ((dmStackDerivedPullback y hKc hP).obj X₂))
    (hc₂ : c₂.hom = dualPullback hKc hP y X₂)
    {d₀ : St Ac ⟶ rep SC} (βc : Rc.base ≫ d₀ ≅ b)
    (e₂ : t₂ ≫ sm (schemePower Y (n + 1)).hom ≅ k ≫ b)
    (ei₂ : ∀ j : Fin (n + 1), (t₂ ≫ sm pr(Y,n + 1,j)) ≫ sm Y.hom ≅ k ≫ b)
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
    (pT : ∀ j : Fin (n+1), complexDual Kb ⟶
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
      (dmStackDerivedPullback (t ≫ sm pr(Y,n+1,j)) (dm Y.left) hP).obj
        (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (hwl : w (Fin.last n) = z₀.hom ≫ (dmStackDerivedPullback (x ≫ τ₀.left) hC₀.1 hP).map a₀ ≫
      ((dmDerivedPullbackCompIso ev₀ (x ≫ τ₀.left) (dm Y.left) hC₀.1 hP).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Y.left) hP ε₀).hom.app
          (complexDual (PY.cotangentObject (dm Y.left) bas)))
    (hwc : ∀ j : Fin n, w j.castSucc = (z j).hom ≫
      (dmStackDerivedPullback (x ≫ (τ j).left) (hR j).1 hP).map (a j) ≫
      ((dmDerivedPullbackCompIso (ev j) (x ≫ (τ j).left) (dm Y.left) (hR j).1 hP).symm ≪≫
        dmEtaleDerivedTwoMorphism (dm Y.left) hP (εr j)).hom.app
          (complexDual (PY.cotangentObject (dm Y.left) bas)))
    -- the ordered part and its coordinates
    {W : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (g : St W ⟶ St P)
    (u : St W ⟶ rep (schemePower Y (n + 1)).left)
    (ε₁ : Cell(W,schemeStack (schemePower Y (n + 1)).left; g.vcomp t,u))
    (ε₂ : Cell(W,schemeStack (schemePower Y (n + 1)).left; g.vcomp t₂,u))
    (η₁ : ∀ j : Fin (n+1), Cell(W,schemeStack Y.left; g.vcomp (t.vcomp (sm pr(Y,n+1,j))),
      u.vcomp (sm pr(Y,n+1,j))))
    (η₂ : ∀ j : Fin (n+1), Cell(W,schemeStack Y.left; g.vcomp (t₂.vcomp (sm pr(Y,n+1,j))),
      u.vcomp (sm pr(Y,n+1,j))))
    (hZ₁ : IsIso (dualPullback hP hW g (⨁ Z)))
    (hZ₂ : IsIso (dualPullback hP hW g ((dmStackDerivedPullback y hKc hP).obj X₂)))
    (σ : (pull(u,(dm (schemePower Y (n + 1)).left),hW)).obj (complexDual Kb) ≅
      ⨁ fun j : Fin (n+1) => (pull(u,(dm (schemePower Y (n + 1)).left),hW)).obj
        ((dmStackDerivedPullback (sm pr(Y,n+1,j)) (dm Y.left) (dm (schemePower Y (n + 1)).left)).obj
          (complexDual (PY.cotangentObject (dm Y.left) bas))))
    (hσ : ∀ j, σ.hom ≫ biproduct.π _ j =
      (pull(u,(dm (schemePower Y (n + 1)).left),hW)).map (pT j))
    {Fa : Fin (n+1) → D[W]} {Fc : D[W]}
    (ra : ∀ j, (pull(g,hP,hW)).obj (Z j) ≅ Fa j)
    (rc : (pull(g,hP,hW)).obj ((dmStackDerivedPullback y hKc hP).obj X₂) ≅ Fc)
    (qa : ∀ j, Fa j ⟶ (pull(u,(dm (schemePower Y (n + 1)).left),hW)).obj
        ((dmStackDerivedPullback (sm pr(Y,n+1,j)) (dm Y.left) (dm (schemePower Y (n + 1)).left)).obj
          (complexDual (PY.cotangentObject (dm Y.left) bas))))
    (qc : ∀ j, Fc ⟶ (pull(u,(dm (schemePower Y (n + 1)).left),hW)).obj
        ((dmStackDerivedPullback (sm pr(Y,n+1,j)) (dm Y.left) (dm (schemePower Y (n + 1)).left)).obj
          (complexDual (PY.cotangentObject (dm Y.left) bas))))
    (hqa : ∀ j, (pull(g,hP,hW)).map (w j) ≫
      (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Y,n+1,j))) g (u.vcomp (sm pr(Y,n+1,j)))
        (η₁ j) hP (dm Y.left) hW).hom.app _ ≫
      (dmDerivedPullbackCompIso (sm pr(Y,n+1,j)) u (dm Y.left) (dm (schemePower Y (n + 1)).left)
        hW).hom.app _ = (ra j).hom ≫ qa j)
    (hqc : ∀ j, (pull(g,hP,hW)).map ((dmStackDerivedPullback y hKc hP).map (a₂ j) ≫
        ((dmDerivedPullbackCompIso (mk j) y (dm Y.left) hKc hP).symm ≪≫
          dmEtaleDerivedTwoMorphism (dm Y.left) hP (εc j)).hom.app
            (complexDual (PY.cotangentObject (dm Y.left) bas))) ≫
      (dmEtaleDerivedTriangleComparison (t₂.vcomp (sm pr(Y,n+1,j))) g (u.vcomp (sm pr(Y,n+1,j)))
        (η₂ j) hP (dm Y.left) hW).hom.app _ ≫
      (dmDerivedPullbackCompIso (sm pr(Y,n+1,j)) u (dm Y.left) (dm (schemePower Y (n + 1)).left)
        hW).hom.app _ = rc.hom ≫ qc j)
    :
    let M' := (dmStackDerivedPullback x hT.1 hP).obj
      ((dmStackDerivedPullback τ₀.left hC₀.1 hT.1).obj M₀ ⊞
        ⨁ fun j => (dmStackDerivedPullback (τ j).left (hR j).1 hT.1).obj (N j)) ⊞
      (dmStackDerivedPullback y hKc hP).obj M₂
    ∃ (E₁ E₂ : D[P]) (φ₁ : E₁ ⟶ G.presentation.cotangentObject hP hD)
      (φ₂ : E₂ ⟶ G.presentation.cotangentObject hP hD)
      (i : (E₁ ⊞ E₂) ⊞ M' ≅ Q.obj G.resolution)
      (_ : biprod.inl ≫ i.hom ≫ G.morphism = biprod.desc φ₁ φ₂)
      (X₁ : D[P]) (Θ₁ : E₁ ≅ complexDual X₁)
      (v₁ : X₁ ⟶ (dmStackDerivedPullback t (dm (schemePower Y (n + 1)).left) hP).obj
        (complexDual Kb))
      (_ : pullbackToDual hP (dm (schemePower Y (n + 1)).left) t Kb ≫ complexDualMap v₁ ≫
          Θ₁.inv ≫ φ₁ =
        (dmStackDerivedPullback t (dm (schemePower Y (n + 1)).left) hP).map φ.hom ≫
          (RelativeDmCotangentDescent (dm (schemePower Y (n + 1)).left) hP bas hD
            (sm (schemePower Y (n + 1)).hom) k t b e Lp G.presentation).val)
      (X₃ : D[P]) (Θ₃ : E₂ ≅ complexDual X₃)
      (v₂ : X₃ ⟶ (dmStackDerivedPullback t₂ (dm (schemePower Y (n + 1)).left) hP).obj
        (complexDual Kb))
      (_ : pullbackToDual hP (dm (schemePower Y (n + 1)).left) t₂ Kb ≫ complexDualMap v₂ ≫
          Θ₃.inv ≫ φ₂ =
        (dmStackDerivedPullback t₂ (dm (schemePower Y (n + 1)).left) hP).map φ.hom ≫
          (RelativeDmCotangentDescent (dm (schemePower Y (n + 1)).left) hP bas hD
            (sm (schemePower Y (n + 1)).hom) k t₂ b e₂ Lp G.presentation).val)
      (i₁ : (pull(g,hP,hW)).obj (complexDual X₁) ≅ complexDual (⨁ Fa))
      (_ : (pull(g,hP,hW)).map (complexDualMap v₁) ≫ i₁.hom =
        dualPullback hP hW g _ ≫
          complexDualMap ((dtri((dm (schemePower Y (n + 1)).left),hP,hW,t,g,ε₁)).inv.app _) ≫
          complexDualMap ((biproduct.lift fun j => biproduct.π Fa j ≫ qa j) ≫ σ.inv))
      (i₂ : (pull(g,hP,hW)).obj (complexDual X₃) ≅ complexDual Fc),
      (pull(g,hP,hW)).map (complexDualMap v₂) ≫ i₂.hom =
        dualPullback hP hW g _ ≫
          complexDualMap ((dtri((dm (schemePower Y (n + 1)).left),hP,hW,t₂,g,ε₂)).inv.app _) ≫
          complexDualMap ((biproduct.lift fun j => qc j) ≫ σ.inv) := by
  intro M'
  obtain ⟨iso,φ₁,Θ₁,v₁,hv₁,hi,hΘ₁⟩ := bigJFixed_arm_product_coordinates th h k₂ Y PY Lp t b e ei φ hU
    k₀ Θ₀ ev₀ dt₀ a₀ h₀ ε₀ β₀ Z z₀ c₀ hc₀ kk Θ ev dt a ha εr β z c hc pT hpT w hwl hwc
  obtain ⟨v₂,hv₂,hΘ₂⟩ := bigJFixed_centre_product_coordinates Y (n+1) PY Lp hP hD k G Rc t₂ b e₂ ei₂ φ hU
    _ Θ₂ c₂ hc₂ βc mk dt₂ εc pT hpT a₂ ha₂
  have : (pull(g,hP,hW)).Additive := dmStackDerivedPullback_additive _ _ _
  obtain ⟨L₁,hL₁⟩ := sumIso (pull(g,hP,hW)) Z Fa ra
  obtain ⟨i₁,hi₁⟩ := Stack.bigJFixed_power_value_pull (dm Y.left)
    (dm (schemePower Y (n + 1)).left) hP hW (fun j => sm pr(Y,n+1,j)) t g u ε₁ η₁ _ pT L₁ hZ₁ v₁
    _ hv₁ σ hσ ((biproduct.lift fun j => biproduct.π Fa j ≫ qa j) ≫ σ.inv) 
    (fun j => pushCoord (pull(g,hP,hW)) (liftCoord σ _ j) (hL₁ j) (hqa j))
  obtain ⟨i₂,hi₂⟩ := Stack.bigJFixed_power_value_pull (dm Y.left)
    (dm (schemePower Y (n + 1)).left) hP hW (fun j => sm pr(Y,n+1,j)) t₂ g u ε₂ η₂ _ pT rc hZ₂ v₂
    _ hv₂ σ hσ ((biproduct.lift fun j => qc j) ≫ σ.inv) 
    (fun j => (hqc j).trans (congrArg (rc.hom ≫ ·) (liftCoord σ qc j).symm))
  exact ⟨_,_,φ₁,_,iso,hi,_,Θ₁,v₁,hΘ₁,_,_,v₂,hΘ₂,i₁,hi₁,i₂,hi₂⟩

end HodgeAtoms
