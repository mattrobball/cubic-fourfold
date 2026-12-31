module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

universe u

namespace HodgeAtoms

/-- A section with affine coordinate m has coordinate 1 ⊗ m on a further
affine pullback, using the canonical composition and scalar extension maps. -/
theorem affinePullback_section_of_tilde
    {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
    {W : Scheme.{u}} (v : Spec (CommRingCat.of K) ⟶ W)
    (M : W.Modules) (U : W.Opens) (hv : ⊤ ≤ v ⁻¹ᵁ U) (s : Γ(M, U))
    (N : ModuleCat.{u} K)
    (e : (Scheme.Modules.pullback v).obj M ≅ (tilde.functor (CommRingCat.of K)).obj N)
    (m : N) (he : e.hom.app ⊤ (v.pullbackSectionsLE M U ⊤ hv s) =
      tilde.toOpen (R := CommRingCat.of K) N ⊤ m) :
    let φ := CommRingCat.ofHom (algebraMap K L)
    let ρ := Spec.map φ
    let E := ((Scheme.Modules.pullbackComp ρ v).app M).symm ≪≫
      (Scheme.Modules.pullback ρ).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).app N ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L) N)
    E.hom.app ⊤ ((ρ ≫ v).pullbackSectionsLE M U ⊤
      (ρ.preimage_top.ge.trans (Set.preimage_mono hv)) s) =
        tilde.toOpen (R := CommRingCat.of L) (ModuleCat.of L (L ⊗[K] N)) ⊤
          ((1 : L) ⊗ₜ[K] m) := by
  intro φ ρ E
  have hc := Scheme.Hom.pullbackSectionsLE_comp v M U ρ ⊤ hv ρ.preimage_top.ge s
  have hn := Scheme.Hom.pullbackSectionsLE_naturality ρ
    ((Scheme.Modules.pullback v).obj M) ⊤ ⊤ ρ.preimage_top.ge e.hom
    (v.pullbackSectionsLE M U ⊤ hv s)
  simp only [E, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hc, hn, he]
  have htop := Scheme.Hom.pullbackSectionsLE_top ρ ((tilde.functor (CommRingCat.of K)).obj N)
    (tilde.toOpen (R := CommRingCat.of K) N ⊤ m)
  have hunit := htop.trans (Scheme.Hom.pullbackSections_apply ρ
    ((tilde.functor (CommRingCat.of K)).obj N) ⊤ (tilde.toOpen (R := CommRingCat.of K) N ⊤ m))
  refine (congrArg (fun z => ((tilde.functor (CommRingCat.of L)).map
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) N).hom).app ⊤
    (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app N).app ⊤ z))
      hunit).trans ?_
  have ht := TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ N m
  have hm := TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
    (R := CommRingCat.of L) (ModuleCat.extendScalarsAlgebraMapIso (S := L) N).hom ⊤
    ((1 : L) ⊗ₜ[K, algebraMap K L] m)
  have hout := congrArg (fun z => tilde.toOpen (R := CommRingCat.of L)
    (ModuleCat.of L (L ⊗[K] N)) ⊤ z)
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul N (1 : L) m)
  exact (congrArg (fun z => ((tilde.functor (CommRingCat.of L)).map
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) N).hom).app ⊤ z) ht).trans (hm.trans hout)

end HodgeAtoms
