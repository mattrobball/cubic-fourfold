module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import StacksFrontier.AlgebraicGeometry.C1573Port.PullbackSections.AffineAdjointIso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u v

/-- Let `κ : E ⟶ m_* E'` exhibit the sections of `E'` over `m⁻¹ O` as the extension of scalars of
the sections of `E` over `O`, for every affine open `O`. Then the adjoint `m^* E ⟶ E'` of `κ` is
bijective on global sections. -/
theorem bijective_appTop_adjoint_of_affine_baseChange
    {Z Z' : Scheme.{u}} (m : Z' ⟶ Z) [IsAffineHom m]
    (E : Z.Modules) [E.IsQuasicoherent] (E' : Z'.Modules)
    (κ : E ⟶ (Scheme.Modules.pushforward m).obj E')
    (hκ : ∀ O : Z.Opens, IsAffineOpen O → ∀ (T : Type u) [AddCommGroup T]
      [Module Γ(Z', m ⁻¹ᵁ O) T] (g : Γ(E, O) → T), (∀ x y, g (x + y) = g x + g y) →
        (∀ (r : Γ(Z, O)) x, g (r • x) = m.app O r • g x) →
        ∃! g' : Γ(E', m ⁻¹ᵁ O) → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
          (∀ (r : Γ(Z', m ⁻¹ᵁ O)) z, g' (r • z) = r • g' z) ∧
          ∀ x, g' (κ.app O x) = g x) :
    Function.Bijective
        ((((Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv E E').symm κ).app ⊤) ∧
      ∀ x : Γ(E, ⊤),
        (((Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv E E').symm κ).app ⊤
          (m.pullbackSectionsLE E ⊤ ⊤ le_top x) = κ.app ⊤ x := by
  set k := ((Scheme.Modules.pullbackPushforwardAdjunction m).homEquiv E E').symm κ with hk
  have hunit : (Scheme.Modules.pullbackPushforwardAdjunction m).unit.app E ≫
      (Scheme.Modules.pushforward m).map k = κ := by
    exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have key : ∀ (O : Z.Opens) (x : Γ(E, O)),
      k.app (m ⁻¹ᵁ O) (m.pullbackSectionsLE E O (m ⁻¹ᵁ O) le_rfl x) = κ.app O x := by
    intro O x
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply]
    exact congrArg (fun f : E ⟶ (Scheme.Modules.pushforward m).obj E' => f.app O x) hunit
  have hbij : ∀ O : Z.Opens, IsAffineOpen O → Function.Bijective (k.app (m ⁻¹ᵁ O)) := by
    intro O hO
    have hV : IsAffineOpen (m ⁻¹ᵁ O) := hO.preimage m
    letI : Algebra Γ(Z, O) Γ(Z', m ⁻¹ᵁ O) := (m.appLE O (m ⁻¹ᵁ O) le_rfl).hom.toAlgebra
    letI : Module Γ(Z, O) Γ((Scheme.Modules.pullback m).obj E, m ⁻¹ᵁ O) :=
      Module.compHom _ (algebraMap Γ(Z, O) Γ(Z', m ⁻¹ᵁ O))
    haveI : IsScalarTower Γ(Z, O) Γ(Z', m ⁻¹ᵁ O)
        Γ((Scheme.Modules.pullback m).obj E, m ⁻¹ᵁ O) := .of_algebraMap_smul fun _ _ => rfl
    let φ : Γ(E, O) →ₗ[Γ(Z, O)] Γ((Scheme.Modules.pullback m).obj E, m ⁻¹ᵁ O) :=
      { toFun := m.pullbackSectionsLE E O (m ⁻¹ᵁ O) le_rfl
        map_add' := map_add _
        map_smul' := fun r x => (m.pullbackSectionsLE E O (m ⁻¹ᵁ O) le_rfl).map_smulₛₗ r x }
    have hbc : IsBaseChange Γ(Z', m ⁻¹ᵁ O) φ :=
      m.isBaseChange_pullbackSectionsLE E hO hV le_rfl (fun _ => rfl) φ (fun _ => rfl)
    have hκsmul : ∀ (r : Γ(Z, O)) (x : Γ(E, O)), κ.app O (r • x) =
        (show Γ(E', m ⁻¹ᵁ O) from (m.app O r) • (show Γ(E', m ⁻¹ᵁ O) from κ.app O x)) :=
      fun r x => κ.app_smul r x
    have happ : m.appLE O (m ⁻¹ᵁ O) le_rfl = m.app O := Scheme.Hom.appLE_eq_app m
    obtain ⟨g', ⟨g'add, g'smul, g'κ⟩, -⟩ := hκ O hO
      Γ((Scheme.Modules.pullback m).obj E, m ⁻¹ᵁ O) φ (map_add φ) (fun r x => by
        rw [map_smul]
        change (m.appLE O (m ⁻¹ᵁ O) le_rfl) r • φ x = _
        rw [happ])
    have h1 : ∀ z, g' (k.app (m ⁻¹ᵁ O) z) = z := by
      let l : Γ((Scheme.Modules.pullback m).obj E, m ⁻¹ᵁ O) →ₗ[Γ(Z', m ⁻¹ᵁ O)]
          Γ((Scheme.Modules.pullback m).obj E, m ⁻¹ᵁ O) :=
        { toFun := fun z => g' (k.app (m ⁻¹ᵁ O) z)
          map_add' := fun x y => by rw [map_add, g'add]
          map_smul' := fun r z => by
            rw [Scheme.Modules.Hom.app_smul]
            exact g'smul r _ }
      have : l = LinearMap.id := by
        refine hbc.algHom_ext _ _ fun x => ?_
        change g' (k.app (m ⁻¹ᵁ O) (m.pullbackSectionsLE E O (m ⁻¹ᵁ O) le_rfl x)) = φ x
        rw [key, g'κ]
      exact fun z => LinearMap.congr_fun this z
    have h2 : ∀ y, k.app (m ⁻¹ᵁ O) (g' y) = y := by
      obtain ⟨_, -, huniq⟩ := hκ O hO Γ(E', m ⁻¹ᵁ O) (fun x => κ.app O x)
        (fun x y => map_add (κ.app O).hom x y) hκsmul
      have e1 := huniq (fun y => k.app (m ⁻¹ᵁ O) (g' y))
        ⟨fun x y => by
          change k.app (m ⁻¹ᵁ O) (g' (x + y)) = _
          rw [g'add, map_add],
         fun r z => by
          change k.app (m ⁻¹ᵁ O) (g' (r • z)) = _
          rw [g'smul, Scheme.Modules.Hom.app_smul],
         fun x => by
          change k.app (m ⁻¹ᵁ O) (g' (κ.app O x)) = _
          rw [g'κ]
          exact key O x⟩
      have e2 := huniq (fun y => y) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      exact fun y => congrFun (e1.trans e2.symm) y
    exact Function.bijective_iff_has_inverse.mpr ⟨g', h1, h2⟩
  have hiso : IsIso ((Scheme.Modules.pushforward m).map k) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.C1573.isIso_of_bijective_app_affineOpens _
      (fun O => hbij O.1 O.2)
  refine ⟨?_, fun x => key ⊤ x⟩
  let i := asIso ((Scheme.Modules.pushforward m).map k)
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y => i.inv.app ⊤ y, fun z => ?_, fun y => ?_⟩
  · exact congrArg (fun f : (Scheme.Modules.pushforward m).obj
      ((Scheme.Modules.pullback m).obj E) ⟶ _ => f.app ⊤ z) i.hom_inv_id
  · exact congrArg (fun f : (Scheme.Modules.pushforward m).obj E' ⟶ _ => f.app ⊤ y)
      i.inv_hom_id

/-- Let `E` be a fibre-acyclic finite locally free module on a proper flat scheme `Z` over an
affine `S₁`, let `A → S₁` be a map from an affine scheme, `Z' = A ×_{S₁} Z`, and let
`κ : E ⟶ m_* E'` be a base change over every affine open of `Z`. Then `κ` on global sections
exhibits the sections of `E'` as the extension of scalars of the sections of `E` along
`Γ(S₁) → Γ(A)`. -/
theorem existsUnique_appTop_of_affine_baseChange
    {S1 A Z : Scheme.{u}} [IsAffine S1] [IsAffine A] (a : A ⟶ S1) (zV : Z ⟶ S1)
    [IsProper zV] [Flat zV] [LocallyOfFinitePresentation zV]
    (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree Z E)
    (hFibre : ∀ (s : S1) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (zV.fiberι s)).obj E) i))
    (E' : (pullback a zV).Modules)
    (κ : E ⟶ (Scheme.Modules.pushforward (pullback.snd a zV)).obj E')
    (hκ : ∀ O : Z.Opens, IsAffineOpen O → ∀ (T : Type u) [AddCommGroup T]
      [Module Γ(pullback a zV, pullback.snd a zV ⁻¹ᵁ O) T] (g : Γ(E, O) → T),
        (∀ x y, g (x + y) = g x + g y) →
        (∀ (r : Γ(Z, O)) x, g (r • x) = (pullback.snd a zV).app O r • g x) →
        ∃! g' : Γ(E', pullback.snd a zV ⁻¹ᵁ O) → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
          (∀ (r : Γ(pullback a zV, pullback.snd a zV ⁻¹ᵁ O)) z, g' (r • z) = r • g' z) ∧
          ∀ x, g' (κ.app O x) = g x)
    (T : Type v) [AddCommGroup T] [Module Γ(A, ⊤) T] (g : Γ(E, ⊤) → T)
    (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (c : Γ(S1, ⊤)) (x : Γ(E, ⊤)), g (zV.appTop c • x) = a.appTop c • g x) :
    ∃! g' : Γ(E', ⊤) → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
      (∀ (r : Γ(A, ⊤)) z, g' ((pullback.fst a zV).appTop r • z) = r • g' z) ∧
      ∀ x : Γ(E, ⊤), g' (κ.app ⊤ x) = g x := by
  haveI : E.IsQuasicoherent := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree E hE
  haveI : IsAffineHom a := inferInstance
  haveI : IsAffineHom (pullback.snd a zV) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback a zV)
      inferInstance
  obtain ⟨hbij, hpull⟩ := bijective_appTop_adjoint_of_affine_baseChange
    (pullback.snd a zV) E E' κ hκ
  set k := ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd a zV)).homEquiv
    E E').symm κ with hk
  obtain ⟨hG, -, hbase⟩ := acyclicPushforwardBaseChange zV E hE hFibre
  haveI : ((Scheme.Modules.pushforward zV).obj E).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hG
  have w : CommSq (pullback.snd a zV) (pullback.fst a zV) zV a :=
    ⟨(pullback.condition (f := a) (g := zV)).symm⟩
  haveI : IsIso ((Scheme.Modules.pushforwardBaseChange w).app E) := (hbase a).1
  set N : A.Modules := (Scheme.Modules.pushforward (pullback.fst a zV)).obj
    ((Scheme.Modules.pullback (pullback.snd a zV)).obj E) with hN
  let α : (Scheme.Modules.pullback a).obj ((Scheme.Modules.pushforward zV).obj E) ⟶ N :=
    (Scheme.Modules.pushforwardBaseChange w).app E
  haveI : IsIso α := (hbase a).1
  haveI : IsIso (α.app ⊤) := by
    let i := asIso α
    refine ⟨i.inv.app ⊤, ?_, ?_⟩
    · exact congrArg (fun f : (Scheme.Modules.pullback a).obj
        ((Scheme.Modules.pushforward zV).obj E) ⟶ _ => f.app ⊤) i.hom_inv_id
    · exact congrArg (fun f : N ⟶ _ => f.app ⊤) i.inv_hom_id
  letI : Algebra Γ(S1, ⊤) Γ(A, ⊤) := (a.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have happ : a.appLE ⊤ ⊤ le_top = a.appTop := Scheme.Hom.appLE_eq_app a
  letI : Module Γ(S1, ⊤) Γ(N, ⊤) := Module.compHom _ (algebraMap Γ(S1, ⊤) Γ(A, ⊤))
  haveI : IsScalarTower Γ(S1, ⊤) Γ(A, ⊤) Γ(N, ⊤) :=
    .of_algebraMap_smul fun _ _ => rfl
  have hcomp : ∀ s : Γ((Scheme.Modules.pushforward zV).obj E, ⊤),
      α.app ⊤ (a.pullbackSectionsLE ((Scheme.Modules.pushforward zV).obj E) ⊤ ⊤ le_top s) =
        (pullback.snd a zV).pullbackSectionsLE E ⊤ ⊤ le_top
          (show Γ(E, ⊤) from s) := fun s =>
    Scheme.Modules.pushforwardBaseChange_app_app_pullbackSectionsLE w E ⊤ ⊤ le_top s
  let φ : Γ((Scheme.Modules.pushforward zV).obj E, ⊤) →ₗ[Γ(S1, ⊤)] Γ(N, ⊤) :=
    { toFun := fun s => α.app ⊤
        (a.pullbackSectionsLE ((Scheme.Modules.pushforward zV).obj E) ⊤ ⊤ le_top s)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [(a.pullbackSectionsLE ((Scheme.Modules.pushforward zV).obj E) ⊤ ⊤ le_top).map_smulₛₗ,
          Scheme.Modules.Hom.app_smul]
        rfl }
  have hbc : IsBaseChange Γ(A, ⊤) φ :=
    a.isBaseChange_app_pullbackSectionsLE_of_isIso ((Scheme.Modules.pushforward zV).obj E)
      α (isAffineOpen_top S1) (isAffineOpen_top A) le_top (fun _ => rfl) φ (fun _ => rfl)
  letI : Module Γ(S1, ⊤) T := Module.compHom T (algebraMap Γ(S1, ⊤) Γ(A, ⊤))
  haveI : IsScalarTower Γ(S1, ⊤) Γ(A, ⊤) T := .of_algebraMap_smul fun _ _ => rfl
  let gl : Γ((Scheme.Modules.pushforward zV).obj E, ⊤) →ₗ[Γ(S1, ⊤)] T :=
    { toFun := g
      map_add' := hadd
      map_smul' := fun c x => by
        refine (hsmul c x).trans ?_
        change _ = (a.appLE ⊤ ⊤ le_top) c • g x
        rw [happ] }
  let e : Γ(N, ⊤) ≃+ Γ(E', ⊤) := AddEquiv.ofBijective (k.app ⊤).hom hbij
  have hφ : ∀ s, e (φ s) = κ.app ⊤ (show Γ(E, ⊤) from s) := fun s =>
    (congrArg (k.app ⊤) (hcomp s)).trans (hpull s)
  have hesmul : ∀ (r : Γ(A, ⊤)) (z : Γ(N, ⊤)),
      e (r • z) = (pullback.fst a zV).appTop r • e z := fun r z =>
    k.app_smul ((pullback.fst a zV).appTop r) z
  have hesymm : ∀ (r : Γ(A, ⊤)) (y : Γ(E', ⊤)),
      e.symm ((pullback.fst a zV).appTop r • y) = r • e.symm y := by
    intro r y
    apply e.injective
    rw [e.apply_symm_apply]
    exact (((hesmul r _).trans (congrArg _ (e.apply_symm_apply y)))).symm
  refine ⟨fun y => hbc.lift gl (e.symm y), ⟨fun x y => ?_, fun r z => ?_, fun x => ?_⟩, ?_⟩
  · change hbc.lift gl (e.symm (x + y)) = _
    rw [map_add, map_add]
  · change hbc.lift gl (e.symm ((pullback.fst a zV).appTop r • z)) = _
    rw [hesymm]
    exact (hbc.lift gl).map_smul r _
  · change hbc.lift gl (e.symm (κ.app ⊤ x)) = _
    rw [← hφ x, e.symm_apply_apply]
    exact hbc.lift_eq gl x
  · rintro g'' ⟨h1, h2, h3⟩
    let l : Γ(N, ⊤) →ₗ[Γ(A, ⊤)] T :=
      { toFun := fun z => g'' (e z)
        map_add' := fun x y => by rw [map_add, h1]
        map_smul' := fun r z => by rw [hesmul, h2]; rfl }
    have : l = hbc.lift gl := by
      refine hbc.algHom_ext _ _ fun x => ?_
      change g'' (e (φ x)) = hbc.lift gl (φ x)
      rw [hφ, h3, hbc.lift_eq]
      rfl
    funext y
    have := LinearMap.congr_fun this (e.symm y)
    change g'' (e (e.symm y)) = _ at this
    rwa [e.apply_symm_apply] at this

end HodgeAtoms
