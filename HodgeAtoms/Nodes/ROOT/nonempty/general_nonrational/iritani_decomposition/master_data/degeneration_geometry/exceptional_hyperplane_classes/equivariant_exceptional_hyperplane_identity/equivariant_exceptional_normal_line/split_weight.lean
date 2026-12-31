module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_scalar_mul

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "pback" => Scheme.Modules.pullback

/-- Pulling back multiplication by a global section along `k`, then composing with
any morphism `ψ` out of the pullback, equals `ψ` followed by multiplication by the
pulled-back section. This is the one transport step moving a weight scalar across
pullback comparisons and bridge morphisms. -/
theorem pullback_smul_transports {V P : Scheme} (k : V ⟶ P) {M : P.Modules} (w : Γ(P, ⊤))
    {Y : V.Modules} (ψ : (pback k).obj M ⟶ Y) :
    (pback k).map (globalSectionsSmul M w) ≫ ψ = ψ ≫ globalSectionsSmul Y (k.appTop w) := by
  rw [pullback_map_globalSectionsSmul]
  exact globalSectionsSmul_naturality ψ _

/-- The unit law for a morphism twisted by a global section whose pullback along
the unit section is `1`: twist the given unit law by scalar multiplication. -/
theorem splitWeightedUnit {P X : Scheme} {a q : P ⟶ X} {u : X ⟶ P}
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X) {F : X.Modules}
    (φ : (pback a).obj F ⟶ (pback q).obj F)
    (huφ : (pullbackId X).inv.app F ≫ (pullbackCongr hua.symm).hom.app F ≫
      (pullbackComp u a).inv.app F ≫ (pback u).map φ ≫
      (pullbackComp u q).hom.app F ≫ (pullbackCongr huq).hom.app F ≫
      (pullbackId X).hom.app F = 𝟙 F)
    (w : Γ(P, ⊤)) (hu : u.appTop w = 1) :
    (pullbackId X).inv.app F ≫ (pullbackCongr hua.symm).hom.app F ≫
      (pullbackComp u a).inv.app F ≫
      (pback u).map (φ ≫ globalSectionsSmul ((pback q).obj F) w) ≫
      (pullbackComp u q).hom.app F ≫ (pullbackCongr huq).hom.app F ≫
      (pullbackId X).hom.app F = 𝟙 F := by
  simp only [Functor.map_comp, Category.assoc]
  rw [pullback_smul_transports u w ((pullbackComp u q).hom.app F ≫
      (pullbackCongr huq).hom.app F ≫ (pullbackId X).hom.app F), hu,
    globalSectionsSmul_one, Category.comp_id]
  simpa only [Category.assoc] using huφ

/-- The cocycle law for a morphism twisted by a global section whose pullback along
multiplication is the product of its pullbacks along the two factor maps: twist the
given cocycle law by scalar multiplication, using that scalar multiplication
commutes with every bridge morphism and that the section pullbacks multiply. -/
theorem splitWeightedCocycle {P X V : Scheme} {a q : P ⟶ X} {m b r : V ⟶ P}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q) {F : X.Modules}
    (φ : (pback a).obj F ⟶ (pback q).obj F)
    (hc : (pullbackComp m a).inv.app F ≫ (pback m).map φ ≫
        (pullbackComp m q).hom.app F ≫ (pullbackCongr hmq).hom.app F =
      (pullbackCongr hma).hom.app F ≫ (pullbackComp b a).inv.app F ≫ (pback b).map φ ≫
        (pullbackComp b q).hom.app F ≫ (pullbackCongr hbq).hom.app F ≫
        (pullbackComp r a).inv.app F ≫ (pback r).map φ ≫
        (pullbackComp r q).hom.app F)
    (w : Γ(P, ⊤)) (hm : m.appTop w = r.appTop w * b.appTop w) :
    (pullbackComp m a).inv.app F ≫
        (pback m).map (φ ≫ globalSectionsSmul ((pback q).obj F) w) ≫
        (pullbackComp m q).hom.app F ≫ (pullbackCongr hmq).hom.app F =
      (pullbackCongr hma).hom.app F ≫ (pullbackComp b a).inv.app F ≫
        (pback b).map (φ ≫ globalSectionsSmul ((pback q).obj F) w) ≫
        (pullbackComp b q).hom.app F ≫ (pullbackCongr hbq).hom.app F ≫
        (pullbackComp r a).inv.app F ≫
        (pback r).map (φ ≫ globalSectionsSmul ((pback q).obj F) w) ≫
        (pullbackComp r q).hom.app F := by
  have hε : globalSectionsSmul ((pback r).obj ((pback q).obj F)) (b.appTop w) ≫
        (pullbackComp r q).hom.app F =
      (pullbackComp r q).hom.app F ≫
        globalSectionsSmul ((pback (r ≫ q)).obj F) (b.appTop w) :=
    globalSectionsSmul_naturality _ _
  simp only [Functor.map_comp, Category.assoc]
  rw [pullback_smul_transports m w ((pullbackComp m q).hom.app F ≫
        (pullbackCongr hmq).hom.app F),
    reassoc_of% (pullback_smul_transports b w ((pullbackComp b q).hom.app F)),
    reassoc_of% (globalSectionsSmul_naturality ((pullbackCongr hbq).hom.app F)
      (b.appTop w)),
    reassoc_of% (globalSectionsSmul_naturality ((pullbackComp r a).inv.app F)
      (b.appTop w)),
    reassoc_of% (globalSectionsSmul_naturality ((pback r).map φ) (b.appTop w)),
    reassoc_of% (globalSectionsSmul_naturality
      ((pback r).map (globalSectionsSmul ((pback q).obj F) w)) (b.appTop w)),
    hε,
    reassoc_of% (pullback_smul_transports r w ((pullbackComp r q).hom.app F)),
    ← globalSectionsSmul_mul, mul_comm (b.appTop w) (r.appTop w), ← hm]
  exact (reassoc_of% hc) _

set_option backward.isDefEq.respectTransparency false in
/-- Multiplicativity of the inverse weight character along the torus
multiplication: pulling the weight section back along multiplication gives the
product of the two factor pullbacks. -/
theorem splitWeightMul
    {X : Scheme} (pθ : X ⟶ S) [ModObj T (Over.mk pθ)] :
    ((Over.forget S).map (μ[T] ▷ Over.mk pθ)).appTop
        ((fst T (Over.mk pθ)).left.appTop
          ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
              (MonoidAlgebra.single
                (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))))) =
      ((Over.forget S).map ((α_ T T (Over.mk pθ)).hom ≫ snd T (T ⊗ Over.mk pθ))).appTop
        ((fst T (Over.mk pθ)).left.appTop
          ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
              (MonoidAlgebra.single
                (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))))) *
      ((Over.forget S).map ((α_ T T (Over.mk pθ)).hom ≫
        (T ◁ ModObj.smul (M := T) (X := Over.mk pθ)))).appTop
        ((fst T (Over.mk pθ)).left.appTop
          ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
              (MonoidAlgebra.single
                (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))))) := by
  set π : (T ⊗ Over.mk pθ).left ⟶ (T).left := (fst T (Over.mk pθ)).left with hπdef
  set invCharacter : Γ((T).left, ⊤) :=
    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
        (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))) with hinvChardef
  set invWeight : Γ((T ⊗ Over.mk pθ).left, ⊤) := π.appTop invCharacter with hinvWeightdef
  set m : ((T ⊗ T) ⊗ Over.mk pθ).left ⟶ (T ⊗ Over.mk pθ).left :=
    (Over.forget S).map (μ[T] ▷ Over.mk pθ) with hmdef
  set b : ((T ⊗ T) ⊗ Over.mk pθ).left ⟶ (T ⊗ Over.mk pθ).left :=
    (Over.forget S).map ((α_ T T (Over.mk pθ)).hom ≫
      (T ◁ ModObj.smul (M := T) (X := Over.mk pθ))) with hbdef
  set r : ((T ⊗ T) ⊗ Over.mk pθ).left ⟶ (T ⊗ Over.mk pθ).left :=
    (Over.forget S).map ((α_ T T (Over.mk pθ)).hom ≫ snd T (T ⊗ Over.mk pθ)) with hrdef
  have heqTopGen : ∀ {A B : Scheme} (h : A = B) (x : Γ(B, ⊤)),
      (eqToHom h).appTop x = h.symm ▸ x := by
    intro A B h x
    cases h
    simp
  have htopid : ∀ {V : Scheme} (x : Γ(V, ⊤)),
      V.presheaf.map ((⊤ : V.Opens).leTop.op) x = x := by
    intro V x
    rw [show ((⊤ : V.Opens).leTop.op) = 𝟙 (Opposite.op (⊤ : V.Opens)) from rfl]
    simp
  have hF2 : m.appTop invWeight = r.appTop invWeight * b.appTop invWeight := by
    have hcomp : ∀ {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)),
        (f ≫ g).appTop x = f.appTop (g.appTop x) := by
      intro A B C f g x
      rw [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply]
    have hmπ : m ≫ π = ((fst (T ⊗ T) (Over.mk pθ)) ≫ μ[T]).left := by
      show (((μ[T] ▷ Over.mk pθ) ≫ fst T (Over.mk pθ))).left = _
      rw [whiskerRight_fst]
    have hbπ : b ≫ π = ((fst (T ⊗ T) (Over.mk pθ)) ≫ fst T T).left := by
      show ((((α_ T T (Over.mk pθ)).hom ≫ (T ◁ ModObj.smul (M := T) (X := Over.mk pθ))) ≫
        fst T (Over.mk pθ))).left = _
      rw [Category.assoc, whiskerLeft_fst, CartesianMonoidalCategory.associator_hom_fst]
    have hrπ : r ≫ π = ((fst (T ⊗ T) (Over.mk pθ)) ≫ snd T T).left := by
      show ((((α_ T T (Over.mk pθ)).hom ≫ snd T (T ⊗ Over.mk pθ)) ≫
        fst T (Over.mk pθ))).left = _
      rw [Category.assoc, CartesianMonoidalCategory.associator_hom_snd_fst]
    have hmulπ : ((fst (T ⊗ T) (Over.mk pθ)) ≫ fst T T) *
          ((fst (T ⊗ T) (Over.mk pθ)) ≫ snd T T) =
        (fst (T ⊗ T) (Over.mk pθ)) ≫ μ[T] := by
      rw [CategoryTheory.Hom.mul_def]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [CartesianMonoidalCategory.lift_fst]
      · rw [CartesianMonoidalCategory.lift_snd]
    have hcastχ : invCharacter =
        (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
          ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
            (MonoidAlgebra.single
              (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))) :=
      heqTopGen _ _
    have hscalar := normalizedAffineScalarMul (TauCeti.SplitTorus.characterGroup (Fin 1))
      ((fst (T ⊗ T) (Over.mk pθ)) ≫ fst T T) ((fst (T ⊗ T) (Over.mk pθ)) ≫ snd T T)
      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (W := ⊤)
    rw [hmulπ] at hscalar
    rw [htopid, htopid, htopid] at hscalar
    rw [← hcastχ] at hscalar
    calc m.appTop invWeight
        = (((fst (T ⊗ T) (Over.mk pθ)) ≫ μ[T]).left).appTop invCharacter := by
          show (m ≫ π).appTop invCharacter = _
          rw [hmπ]
      _ = (((fst (T ⊗ T) (Over.mk pθ)) ≫ fst T T).left).appTop invCharacter *
            (((fst (T ⊗ T) (Over.mk pθ)) ≫ snd T T).left).appTop invCharacter := hscalar
      _ = r.appTop invWeight * b.appTop invWeight := by
          rw [← hbπ, ← hrπ, hcomp, hcomp]
          simp only [← hinvWeightdef]
          rw [mul_comm]

  exact hF2

set_option backward.isDefEq.respectTransparency false in
/-- The inverse weight character pulls back to `1` along the unit section of the
torus action: the unit section composed with the first projection is the unit of
the torus, and the inverse character takes the value `1` there. -/
theorem splitUnitInvWeight
    {X : Scheme} (pθ : X ⟶ S) [ModObj T (Over.mk pθ)] :
    ((Over.forget S).map ((λ_ (Over.mk pθ)).inv ≫ (η[T] ▷ Over.mk pθ))).appTop
        ((fst T (Over.mk pθ)).left.appTop
          ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
              (MonoidAlgebra.single
                (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))))) = 1 := by
  set π : (T ⊗ Over.mk pθ).left ⟶ (T).left := (fst T (Over.mk pθ)).left with hπdef
  set invCharacter : Γ((T).left, ⊤) :=
    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
        (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))) with hinvChardef
  set charOne : Γ((T).left, ⊤) :=
    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
        (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) (1 : ℂ))) with hcharOnedef
  set invWeight : Γ((T ⊗ Over.mk pθ).left, ⊤) := π.appTop invCharacter with hinvWeightdef
  set u : (Over.mk pθ).left ⟶ (T ⊗ Over.mk pθ).left :=
    (Over.forget S).map ((λ_ (Over.mk pθ)).inv ≫ (η[T] ▷ Over.mk pθ)) with hudef
  have hcast : ∀ {A B : Scheme} (h : A = B) (x y : Γ(B, ⊤)),
      (eqToHom h).appTop (x * y) = (eqToHom h).appTop x * (eqToHom h).appTop y := by
    intro A B h x y
    cases h
    simp
  have heqTopGen : ∀ {A B : Scheme} (h : A = B) (x : Γ(B, ⊤)),
      (eqToHom h).appTop x = h.symm ▸ x := by
    intro A B h x
    cases h
    simp
  have hF0 : charOne * invCharacter = 1 := by
    rw [hcharOnedef, hinvChardef, ← hcast, ← map_mul, MonoidAlgebra.single_mul_single]
    simp [← ofAdd_add, ← Finsupp.single_add, ← MonoidAlgebra.one_def]
  have htopid : ∀ {V : Scheme} (x : Γ(V, ⊤)),
      V.presheaf.map ((⊤ : V.Opens).leTop.op) x = x := by
    intro V x
    rw [show ((⊤ : V.Opens).leTop.op) = 𝟙 (Opposite.op (⊤ : V.Opens)) from rfl]
    simp
  have hη1 : η[T] = (1 : 𝟙_ (Over S) ⟶ T) := by
    rw [CategoryTheory.Hom.one_def]
    have htoUnit : CartesianMonoidalCategory.toUnit (𝟙_ (Over S)) = 𝟙 _ :=
      Subsingleton.elim _ _
    rw [htoUnit, Category.id_comp]
  have hηη : η[T] * η[T] = η[T] := by rw [hη1, mul_one]
  have hηχ : (η[T]).left.appTop invCharacter = 1 := by
    have hcastχ : invCharacter =
        (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
          ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))).inv
            (MonoidAlgebra.single
              (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))) :=
      heqTopGen _ _
    have hss : (η[T]).left.appTop invCharacter * (η[T]).left.appTop invCharacter =
        (η[T]).left.appTop invCharacter := by
      have h := normalizedAffineScalarMul (TauCeti.SplitTorus.characterGroup (Fin 1))
        η[T] η[T] (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (W := ⊤)
      rw [hηη] at h
      rw [htopid, ← hcastχ] at h
      exact h.symm
    have hst : (η[T]).left.appTop invCharacter * (η[T]).left.appTop charOne = 1 := by
      have hmul : (η[T]).left.appTop (invCharacter * charOne) = 1 := by
        rw [mul_comm, hF0]
        exact map_one _
      rwa [map_mul] at hmul
    calc (η[T]).left.appTop invCharacter
        = (η[T]).left.appTop invCharacter *
            ((η[T]).left.appTop invCharacter * (η[T]).left.appTop charOne) := by
          rw [hst, mul_one]
      _ = ((η[T]).left.appTop invCharacter * (η[T]).left.appTop invCharacter) *
            (η[T]).left.appTop charOne := by rw [mul_assoc]
      _ = (η[T]).left.appTop invCharacter * (η[T]).left.appTop charOne := by rw [hss]
      _ = 1 := hst
  have hcomp : ∀ {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)),
      (f ≫ g).appTop x = f.appTop (g.appTop x) := by
    intro A B C f g x
    rw [Scheme.Hom.comp_appTop, CategoryTheory.ConcreteCategory.comp_apply]
  have huπOver : ((λ_ (Over.mk pθ)).inv ≫ (η[T] ▷ Over.mk pθ)) ≫ fst T (Over.mk pθ) =
      CartesianMonoidalCategory.toUnit (Over.mk pθ) ≫ η[T] := by
    rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _
  have huπ : u ≫ π = (CartesianMonoidalCategory.toUnit (Over.mk pθ)).left ≫ (η[T]).left := by
    have h2 := congrArg CommaMorphism.left huπOver
    simp only [Over.comp_left] at h2
    exact h2
  have hF1u : u.appTop invWeight = 1 := by
    show (u ≫ π).appTop invCharacter = 1
    rw [huπ, hcomp, hηχ]
    exact map_one _
  exact hF1u

/-- Weighted cocycle law in the concrete torus action setting, in the grouped
let form of the linearization structure: from `splitWeightedCocycle` applied to
the canonical action, projection, multiplication and factor maps. -/
theorem splitWeightedCocycleOf
    {X : Scheme} (pθ : X ⟶ S) [ModObj T (Over.mk pθ)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hbase : (ModObj.smul (M := T) (X := Over.mk pθ)).left ≫ θ =
      (snd T (Over.mk pθ)).left ≫ θ)
    {F : X.Modules}
    (φ : (pback (ModObj.smul (M := T) (X := Over.mk pθ)).left).obj F ⟶
      (pback (snd T (Over.mk pθ)).left).obj F) :
    let a := (Over.forget S).map (ModObj.smul (M := T) (X := Over.mk pθ))
    let q := (Over.forget S).map (snd T (Over.mk pθ))
    let m := (Over.forget S).map (μ[T] ▷ Over.mk pθ)
    let b := (Over.forget S).map ((α_ T T (Over.mk pθ)).hom ≫
      (T ◁ ModObj.smul (M := T) (X := Over.mk pθ)))
    let r := (Over.forget S).map ((α_ T T (Over.mk pθ)).hom ≫ snd T (T ⊗ Over.mk pθ))
    ∀ ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄,
      (pullbackComp m a).inv.app F ≫ (pback m).map φ ≫
          (pullbackComp m q).hom.app F ≫ (pullbackCongr hmq).hom.app F =
        (pullbackCongr hma).hom.app F ≫ (pullbackComp b a).inv.app F ≫
          (pback b).map φ ≫ (pullbackComp b q).hom.app F ≫
          (pullbackCongr hbq).hom.app F ≫ (pullbackComp r a).inv.app F ≫
          (pback r).map φ ≫ (pullbackComp r q).hom.app F →
      ∀ (w : Γ((T ⊗ Over.mk pθ).left, ⊤)), m.appTop w = r.appTop w * b.appTop w →
      (pullbackComp m a).inv.app F ≫
          (pback m).map (φ ≫ globalSectionsSmul ((pback q).obj F) w) ≫
          (pullbackComp m q).hom.app F ≫ (pullbackCongr hmq).hom.app F =
        (pullbackCongr hma).hom.app F ≫ (pullbackComp b a).inv.app F ≫
          (pback b).map (φ ≫ globalSectionsSmul ((pback q).obj F) w) ≫
          (pullbackComp b q).hom.app F ≫ (pullbackCongr hbq).hom.app F ≫
          (pullbackComp r a).inv.app F ≫
          (pback r).map (φ ≫ globalSectionsSmul ((pback q).obj F) w) ≫
          (pullbackComp r q).hom.app F := by
  intro a q m b r hma hbq hmq hc w hm
  exact splitWeightedCocycle hma hbq hmq φ hc w hm

end HodgeAtoms
