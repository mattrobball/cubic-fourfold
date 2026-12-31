module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.affine_trivialization
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.AlgebraicGeometry.Fiber

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk"]
/- The chosen witness E is tied to the supplied equivalence e by the first
   conjunct of affine_module_trivialization; thus the section germ below is
   the germ of e applied to the restricted global section. -/
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk»
    {X S : Scheme} (f : X ⟶ S) (L : X.Modules) [L.IsQuasicoherent]
    (σ : L.sections) (x : X) (U : X.Opens) [IsAffine U.toScheme]
    (hx : x ∈ U)
    (e : Γ(L, U) ≃ₗ[Γ(X, U)] Γ(X, U))
    (hfiber : Mono ((Scheme.Modules.pullback (f.fiberι (f x))).map
      ((SheafOfModules.unitHomEquiv L).symm σ))) :
    let s := f x
    let A := S.presheaf.stalk s
    let B := X.presheaf.stalk x
    let φ := (f.stalkMap x).hom
    let J := Ideal.map φ (IsLocalRing.maximalIdeal A)
    let σU := (L.restrictAppIso U.ι ⊤).inv (σ.val (op (U.ι ''ᵁ ⊤)))
    let t := X.presheaf.germ (U.ι ''ᵁ ⊤) x
      (by exact ⟨⟨x, hx⟩, trivial, rfl⟩)
      ((U.ι.appIso ⊤).inv ((affine_module_trivialization X L U e).choose.hom.app ⊤ σU))
    Function.Injective (fun b : B ⧸ J => Ideal.Quotient.mk J t * b) := by
  classical
  dsimp only
  let B := X.presheaf.stalk x
  let J := Ideal.map (f.stalkMap x).hom
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))
  let σU := (L.restrictAppIso U.ι ⊤).inv (σ.val (op (U.ι ''ᵁ ⊤)))
  let E := (affine_module_trivialization X L U e).choose
  let g := f.fiberι (f x)
  let y := f.asFiber x
  have gy : g y = x := f.fiberι_asFiber x
  have hy : g.base y ∈ U := by
    change f.fiberι (f x) y ∈ U
    rw [f.fiberι_asFiber]
    exact hx
  let gOX := (Scheme.Modules.pullback g).obj (SheafOfModules.unit X.ringCatSheaf)
  let gL := (Scheme.Modules.pullback g).obj L
  let gm := (Scheme.Modules.pullback g).map ((SheafOfModules.unitHomEquiv L).symm σ)
  have hpresheafMono : Mono gm.mapPresheaf := by
    change Mono ((Scheme.Modules.toPresheaf (f.fiber (f x))).map gm)
    exact Functor.map_mono _ gm
  have happs (V : (f.fiber (f x)).Opens) :
      Function.Injective ((gm.mapPresheaf).app (op V)) := by
    exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp
      ((NatTrans.mono_iff_mono_app _).mp hpresheafMono (op V))
  have hstalkInjective :
      Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map gm.mapPresheaf) :=
    TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective happs y
  obtain ⟨lam, hlam, hmul⟩ := HodgeAtoms.pullback_section_stalk g L σ U E y hy
  let eps := HodgeAtoms.pullback_section_stalk_linear_trivialization gL
    (g ⁻¹ᵁ U) (HodgeAtoms.pullback_section_stalk_local_trivialization g L U E)
    ⟨y, hy⟩
  let stalkEq := X.presheaf.stalkCongr (.of_eq gy)
  let t := X.presheaf.germ (U.ι ''ᵁ ⊤) x
    (by exact ⟨⟨x, hx⟩, trivial, rfl⟩)
    ((U.ι.appIso ⊤).inv (E.hom.app ⊤ σU))
  let tFiber := X.presheaf.germ (U.ι ''ᵁ ⊤) (g y)
    (by exact ⟨⟨g y, hy⟩, trivial, rfl⟩)
    ((U.ι.appIso ⊤).inv (E.hom.app ⊤ σU))
  have hstalkEq : stalkEq.inv t = tFiber := by
    have hspec : g y ⤳ x := by rw [gy]
    dsimp [stalkEq, t, tFiber]
    simp only [TopCat.Presheaf.stalkCongr_inv]
    rw [← ConcreteCategory.comp_apply]
    have hgerm := TopCat.Presheaf.germ_stalkSpecializes
      (F := X.presheaf) (U := U.ι ''ᵁ ⊤) (y := x)
      (hy := by exact ⟨⟨x, hx⟩, trivial, rfl⟩) (x := g y) hspec
    exact ConcreteCategory.congr_hom hgerm _
  have hmul' (v : gOX.presheaf.stalk y) :
      eps ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map gm.mapPresheaf v) =
        (g.stalkMap y).hom tFiber * lam v := by
    simpa only [tFiber] using hmul v
  have hfiberScalar : Function.Injective (fun c : (f.fiber (f x)).presheaf.stalk y =>
      (g.stalkMap y).hom tFiber * c) := by
    intro a b hab
    obtain ⟨va, hva⟩ := lam.surjective a
    obtain ⟨vb, hvb⟩ := lam.surjective b
    have hmulab : (g.stalkMap y).hom tFiber * a =
        (g.stalkMap y).hom tFiber * b := by simpa only using hab
    have hMid : (g.stalkMap y).hom tFiber * lam va =
        (g.stalkMap y).hom tFiber * lam vb := by
      rw [hva, hvb]
      exact hmulab
    have heqEps : eps ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map gm.mapPresheaf va) =
        eps ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map gm.mapPresheaf vb) :=
      (hmul' va).trans (hMid.trans (hmul' vb).symm)
    have hv : va = vb := hstalkInjective (eps.injective heqEps)
    exact (hva.symm.trans (congrArg lam hv)).trans hvb
  obtain ⟨hJ, θ, hθ⟩ := HodgeAtoms.fiber_stalk_quotient f x
  let ψ : X.presheaf.stalk x →+* (f.fiber (f x)).presheaf.stalk y :=
    ((X.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber x))).inv ≫
      (f.fiberι (f x)).stalkMap y).hom
  have hψt : ψ t = (g.stalkMap y).hom tFiber := by
    change (g.stalkMap y).hom (stalkEq.inv t) = _
    rw [hstalkEq]
  intro a b hab
  apply θ.injective
  have hmulθ : (g.stalkMap y).hom tFiber * θ a =
      (g.stalkMap y).hom tFiber * θ b := by
    rw [← hψt]
    simpa only [map_mul, hθ] using congrArg θ hab
  exact hfiberScalar hmulθ
