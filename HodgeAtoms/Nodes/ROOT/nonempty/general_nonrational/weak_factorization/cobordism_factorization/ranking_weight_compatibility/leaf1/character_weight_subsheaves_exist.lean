module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Opposite
open scoped MonObj TensorProduct

@[expose] public section

namespace HodgeAtoms

section
variable {R : Type} [CommRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "C" => MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))

/-- The character-b summand is one global native subsheaf of E.

Under the same scheme, trivial base action, coherent module E and linearization
L as `normalized_affine_character_comodules`, and given that theorem's single
simultaneous family ρ_U (with its comparison κ_U and its restriction homs),
there is one family `W : ℤ → SheafOfModules.Submodule E` such that, writing
`Eb b = (W b).toSheafOfModules` and `incl b = (W b).ι`, on every affine open
the image `Set.range (Scheme.Modules.Hom.app (incl b) U)` is exactly the
character-b weight space of that same ρ_U. The torus coordinate ring C is
read on `MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))` by the canonical
bialgebra equivalence, and the weight space is
`TauCeti.DiagonalizableGroup.weightSpace` along `CoalgHom.id`. No second
local submodule is chosen.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_subsheaves_exist"]
theorem character_weight_subsheaves_exist
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p))) :
    let Y : Scheme := (G ⊗ Over.mk p).left
    let q : Y ⟶ X := (Over.forget S).map (snd G (Over.mk p))
    let π : Y ⟶ (G).left := (Over.forget S).map (fst G (Over.mk p))
    let hG : (G).left = Spec (CommRingCat.of C) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over S := ⟨p⟩
    letI : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
    letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI : ∀ U : X.Opens,
        Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
      letI : Module Γ(Y, q ⁻¹ᵁ U)
          (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) :=
        (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))).isModule
      Module.compHom _ ((Y.baseRingToStructurePresheaf R).app (op (q ⁻¹ᵁ U))).hom
    let A := {U : X.Opens // IsAffineOpen U}
    let M := fun U : A => E.val.obj (op U.1)
    let N := fun U : A => ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1))
    ∀ (ρ : (U : A) → TauCeti.Comodule R C (M U))
      (κ : (U : A) → (M U ⊗[R] C) ≃ₗ[R] N U),
      (∀ (U : A) (s : M U) (z : C),
        κ U (s ⊗ₜ[R] z) =
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of C)).inv z))) •
              (q.pullbackSections E U.1 s)) →
      (∀ (U : A) (s : M U),
        κ U ((ρ U).coact s) =
          L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
            (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
              (q.pullbackSections E U.1 s))) →
      (∀ (U V : A) (hVU : V.1 ≤ U.1),
        letI : TauCeti.Comodule R C (M U) := ρ U
        letI : TauCeti.Comodule R C (M V) := ρ V
        ∃ r : TauCeti.Comodule.Hom R C (M U) (M V),
          ∀ s : M U, r.toLinearMap s = (E.val.map (homOfLE hVU).op).hom s) →
      ∃ W : ℤ → SheafOfModules.Submodule E,
        ∀ b : ℤ,
          let Eb := (W b).toSheafOfModules
          let incl : Eb ⟶ E := (W b).ι
          ∀ U : A,
            letI : TauCeti.Comodule R C (M U) := ρ U
            Set.range (Scheme.Modules.Hom.app incl U.1) =
              (TauCeti.DiagonalizableGroup.weightSpace (M U) (CoalgHom.id R C)
                (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ)
                  (Finsupp.single (0 : Fin 1) b)) : Set (M U)) := by
  intro Y q π hG A M N ρ κ hκ hρ hres
  classical
  let : X.Over S := ⟨p⟩
  let : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
    let : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  let χ := fun b : ℤ => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
  let Weight := fun (b : ℤ) (U : A) =>
    letI : TauCeti.Comodule R C (M U) := ρ U
    TauCeti.Comodule.weightSpace R _ (M U) (χ b)
  have restrict_weight (b : ℤ) (U V : A) (h : V.1 ≤ U.1) {s : M U}
      (hs : s ∈ Weight b U) :
      (E.val.map (homOfLE h).op).hom s ∈ Weight b V := by
    let : TauCeti.Comodule R C (M U) := ρ U
    let : TauCeti.Comodule R C (M V) := ρ V
    obtain ⟨r, hr⟩ := hres U V h
    rw [← hr s]
    exact r.map_mem_weightSpace hs
  have smul_weight (b : ℤ) (U : A) (r : Γ(X, U.1)) {s : Γ(E, U.1)}
      (hs : s ∈ Weight b U) : r • s ∈ Weight b U := by
    let : TauCeti.Comodule R C (M U) := ρ U
    let z : C := MonoidAlgebra.single (χ b) 1
    have hmem (v : M U) : v ∈ Weight b U ↔ (ρ U).coact v = v ⊗ₜ[R] z :=
      TauCeti.Comodule.mem_weightSpace (v := v)
    have hs' := (hmem s).mp hs
    apply (hmem (r • s)).mpr
    apply (κ U).injective
    have eig := (hρ U s).symm.trans ((congrArg (κ U) hs').trans (hκ U s z))
    rw [hρ U (r • s), hκ U (r • s) z, (q.pullbackSections E U.1).map_smulₛₗ,
      Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, eig]
    let a : Γ(Y, q ⁻¹ᵁ U.1) := q.app U.1 r
    let c : Γ(Y, q ⁻¹ᵁ U.1) :=
      Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
        (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of C)).inv z))
    exact smul_comm a c (q.pullbackSections E U.1 s)
  -- Test membership on every affine open contained in the given open.
  let W : ℤ → SheafOfModules.Submodule E := fun b =>
    { obj := fun U =>
        { carrier := {s | ∀ (V : A) (h : V.1 ≤ U.unop),
              (E.val.map (homOfLE h).op).hom s ∈ Weight b V}
          zero_mem' := by
            intro V h
            rw [map_zero]
            exact (Weight b V).zero_mem
          add_mem' := by
            intro s t hs ht V h
            rw [map_add]
            exact (Weight b V).add_mem (hs V h) (ht V h)
          smul_mem' := by
            intro r s hs V h
            change E.val.map (homOfLE h).op (r • s) ∈ Weight b V
            rw [E.val.map_smul]
            exact smul_weight b V _ (hs V h) }
      map := by
        intro U V f s hs T h
        change E.val.map (homOfLE h).op (E.val.map f s) ∈ Weight b T
        rw [← E.val.map_comp_apply]
        exact hs T (h.trans (leOfHom f.unop))
      isSheaf := by
        intro U s hs V hVU
        let : TauCeti.Comodule R C (M V) := ρ V
        let t : M V := E.val.map (homOfLE hVU).op s
        let t' := TauCeti.Comodule.weightProj R _ (M V) (χ b) t
        change t ∈ Weight b V
        -- The projection and the section agree after restriction to an affine refinement.
        have heq : t' = t := by
          refine TopCat.Presheaf.IsSheaf.section_ext (E.isSheaf) ?_
          intro x hx
          obtain ⟨T, f, hf, hxT⟩ := hs x (hVU hx)
          obtain ⟨D, hD, hxD, hDVT⟩ :=
            TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
              (show x ∈ V.1 ⊓ T from ⟨hx, hxT⟩)
          let D' : A := ⟨D, hD⟩
          have hDV : D ≤ V.1 := hDVT.trans inf_le_left
          have hDT : D ≤ T := hDVT.trans inf_le_right
          let : TauCeti.Comodule R C (M D') := ρ D'
          refine ⟨D, hDV, hxD, ?_⟩
          change E.val.map (homOfLE hDV).op t' = E.val.map (homOfLE hDV).op t
          obtain ⟨r, hr⟩ := hres V D' hDV
          have hwt : E.val.map (homOfLE hDV).op t ∈ Weight b D' := by
            change ∀ (D : A) (h : D.1 ≤ T),
              E.val.map (homOfLE h).op (E.val.map f.op s) ∈ Weight b D at hf
            dsimp only [t]
            rw [← E.val.map_comp_apply]
            have hcomp : (homOfLE hVU).op ≫ (homOfLE hDV).op =
                f.op ≫ (homOfLE hDT).op := Subsingleton.elim _ _
            rw [hcomp, E.val.map_comp_apply]
            exact hf D' hDT
          change (E.val.map (homOfLE hDV).op).hom t' =
            (E.val.map (homOfLE hDV).op).hom t
          rw [← hr t', ← hr t]
          change r t' = r t
          rw [TauCeti.Comodule.Hom.map_weightProj]
          exact TauCeti.Comodule.weightProj_of_mem ((hr t).symm ▸ hwt)
        rw [← heq]
        exact TauCeti.Comodule.weightProj_mem_weightSpace (χ b) t }
  refine ⟨W, ?_⟩
  intro b _ _ U
  let : TauCeti.Comodule R C (M U) := ρ U
  have hId : TauCeti.DiagonalizableGroup.weightSpace (M U) (CoalgHom.id R C) (χ b) =
      Weight b U := by
    refine Submodule.ext fun (s : M U) => ?_
    change _ ↔ s ∈ TauCeti.Comodule.weightSpace R _ (M U) (χ b)
    simp only [TauCeti.DiagonalizableGroup.mem_weightSpace, TauCeti.Comodule.mem_weightSpace]
    rw [show (CoalgHom.id R C).toLinearMap = LinearMap.id from rfl,
      TensorProduct.map_id, LinearMap.id_apply]
  rw [hId]
  ext s
  change (∃ a : (W b).obj (op U.1), (a : M U) = s) ↔ s ∈ Weight b U
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    change ∀ (V : A) (h : V.1 ≤ U.1), E.val.map (homOfLE h).op s ∈ Weight b V at hs
    have hself := hs U le_rfl
    change E.presheaf.map (homOfLE (le_refl U.1)).op s ∈ Weight b U at hself
    have hid : (homOfLE (le_refl U.1)).op = 𝟙 (op U.1) := Subsingleton.elim _ _
    rw [hid, E.presheaf.map_id] at hself
    exact hself
  · intro hs
    exact ⟨⟨s, fun V h => restrict_weight b U V h hs⟩, rfl⟩

end

end HodgeAtoms
