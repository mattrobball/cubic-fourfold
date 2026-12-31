module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Hironaka.Algebra.RegularSmooth.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
import Hironaka.Scheme.IdealSheaf.Derivative.Pullback

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

universe u

/-- Stalks of an étale node chart give formally étale, essentially finite type maps. -/
@[blueprint "etale_node_chart_stalks_formal"]
theorem etale_node_chart_stalks_formal {X : Scheme.{u}} (K : Type u) [Field K]
    (ρ : X ⟶ Spec (CommRingCat.of K))
    (T₀ : Type u) [CommRing T₀]
    (g : Spec (CommRingCat.of T₀) ⟶ X)
    (χ : Spec (CommRingCat.of T₀) ⟶ Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0)))
    (y : Spec (CommRingCat.of T₀)) (hg : Etale g) (hχ : Etale χ)
    (hbase : g ≫ ρ = χ ≫ Spec.algebraMap K (TauCeti.NodeAlgebra K 0))
    (hcoord0 : TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ (χ y).asIdeal)
    (hcoord1 : TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ (χ y).asIdeal) :
    letI : (χ y).asIdeal.IsPrime := (χ y).isPrime
    letI : Algebra K (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
      (g ≫ ρ).stalkAlgebra y
    letI : Algebra K (↑(X.presheaf.stalk (g y))) := ρ.stalkAlgebra (g y)
    TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ (χ y).asIdeal ∧
    TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ (χ y).asIdeal ∧
    IsLocalHom ((χ.stalkMap y).hom.comp
      (Spec.stalkIso (CommRingCat.of (TauCeti.NodeAlgebra K 0)) (χ y)).inv.hom) ∧
    IsLocalHom (g.stalkMap y).hom ∧
    (∀ c : K, ((χ.stalkMap y).hom.comp
        (Spec.stalkIso (CommRingCat.of (TauCeti.NodeAlgebra K 0)) (χ y)).inv.hom)
        (algebraMap K (Localization.AtPrime (χ y).asIdeal) c) =
      algebraMap K (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) c) ∧
    (∀ c : K, (g.stalkMap y).hom (algebraMap K (↑(X.presheaf.stalk (g y))) c) =
      algebraMap K (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) c) ∧
    (letI := ((χ.stalkMap y).hom.comp
        (Spec.stalkIso (CommRingCat.of (TauCeti.NodeAlgebra K 0)) (χ y)).inv.hom).toAlgebra;
      Algebra.FormallyEtale (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y))) ∧
    (letI := ((χ.stalkMap y).hom.comp
        (Spec.stalkIso (CommRingCat.of (TauCeti.NodeAlgebra K 0)) (χ y)).inv.hom).toAlgebra;
      Algebra.EssFiniteType (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y))) ∧
    (letI := (g.stalkMap y).hom.toAlgebra;
      Algebra.FormallyEtale (↑(X.presheaf.stalk (g y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y))) ∧
    (letI := (g.stalkMap y).hom.toAlgebra;
      Algebra.EssFiniteType (↑(X.presheaf.stalk (g y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y))) := by
  haveI : (χ y).asIdeal.IsPrime := (χ y).isPrime
  letI : CommSemiring K := (inferInstance : CommRing K).toCommSemiring
  letI : Algebra K (↑(X.presheaf.stalk (g y))) := ρ.stalkAlgebra (g y)
  haveI : Etale g := hg
  haveI : Etale χ := hχ
  have h1 : (g.stalkMap y).hom.FormallyUnramified := FormallyUnramified.stalkMap g y
  have h2 : (g.stalkMap y).hom.Flat := Flat.stalkMap g y
  have h3 : (g.stalkMap y).hom.EssFiniteType := LocallyOfFiniteType.stalkMap g y
  haveI : (χ y).asIdeal.IsPrime := (χ y).isPrime
  letI : Algebra K (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
    (g ≫ ρ).stalkAlgebra y
  haveI : IsLocalRing (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) := inferInstance
  let sIso := Spec.stalkIso (CommRingCat.of (TauCeti.NodeAlgebra K 0)) (χ y)
  let φRingHom : Localization.AtPrime (χ y).asIdeal →+*
      ↑((Spec (CommRingCat.of T₀)).presheaf.stalk y) :=
    (χ.stalkMap y).hom.comp sIso.inv.hom
  let ψRingHom : (↑(X.presheaf.stalk (g y))) →+* ↑((Spec (CommRingCat.of T₀)).presheaf.stalk y) :=
    (g.stalkMap y).hom
  have hψ_local : IsLocalHom ψRingHom := inferInstance
  haveI : IsLocalHom sIso.inv.hom := by
    have hsurj : Function.Surjective sIso.inv.hom :=
      sIso.symm.commRingCatIsoToRingEquiv.surjective
    exact IsLocalHom.of_surjective sIso.inv.hom hsurj
  haveI : IsLocalHom (χ.stalkMap y).hom := inferInstance
  have hφ_local : IsLocalHom φRingHom :=
    RingHom.isLocalHom_comp (χ.stalkMap y).hom sIso.inv.hom
  let ψ : (↑(X.presheaf.stalk (g y))) →ₐ[K]
      ↑((Spec (CommRingCat.of T₀)).presheaf.stalk y) :=
    { toRingHom := (g.stalkMap y).hom
      commutes' := by
        intro c
        rw [Scheme.Hom.algebraMap_stalkAlgebra ρ (g y),
          Scheme.Hom.algebraMap_stalkAlgebra (g ≫ ρ) y]
        exact Scheme.Hom.germ_stalkMap_apply g ⊤ y trivial
          ((CommRingCat.Hom.hom (Scheme.Hom.app ρ ⊤)
            ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv) c)))
    }
  -- define phi as K-algebra map
  let φ : Localization.AtPrime (χ y).asIdeal →ₐ[K]
      ↑((Spec (CommRingCat.of T₀)).presheaf.stalk y) :=
    { toRingHom := φRingHom
      commutes' := by
        intro c
        -- Step 1: algebraMap K Loc via NodeAlgebra
        have h1 : algebraMap K (Localization.AtPrime (χ y).asIdeal) =
            (algebraMap (TauCeti.NodeAlgebra K 0)
              (Localization.AtPrime (χ y).asIdeal)).comp
              (algebraMap K (TauCeti.NodeAlgebra K 0)) :=
          IsScalarTower.algebraMap_eq K (TauCeti.NodeAlgebra K 0)
            (Localization.AtPrime (χ y).asIdeal)
        rw [h1]
        -- Step 2: sIso.inv of localization map is toStalk germ
        have h2 : (sIso.inv.hom).comp
            (algebraMap (TauCeti.NodeAlgebra K 0)
              (Localization.AtPrime (χ y).asIdeal)) =
            ((Scheme.ΓSpecIso (CommRingCat.of (TauCeti.NodeAlgebra K 0))).inv ≫
              (Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.germ ⊤ (χ y) trivial).hom :=
          congrArg CommRingCat.Hom.hom
            (Spec.algebraMap_stalkIso_inv (χ y))
        have h2' := RingHom.congr_fun h2 (algebraMap K (TauCeti.NodeAlgebra K 0) c)
        simp only [RingHom.comp_apply] at h2'
        -- Unfold phi and expand algebraMaps to germs
        change ((χ.stalkMap y).hom.comp sIso.inv.hom)
            ((algebraMap (TauCeti.NodeAlgebra K 0)
              (Localization.AtPrime (χ y).asIdeal))
              ((algebraMap K (TauCeti.NodeAlgebra K 0)) c)) =
          (algebraMap K (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y))) c
        simp only [RingHom.comp_apply, h2']
        rw [Scheme.Hom.algebraMap_stalkAlgebra (g ≫ ρ) y]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        have h_germ := Scheme.Hom.germ_stalkMap_apply χ ⊤ y trivial
          ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of (TauCeti.NodeAlgebra K 0))).inv)
            ((algebraMap K (TauCeti.NodeAlgebra K 0)) c))
        rw [h_germ]
        congr 1
        have hsec := RingHom.congr_fun
          (congrArg CommRingCat.Hom.hom
            (Scheme.ΓSpecIso_inv_naturality
              (CommRingCat.ofHom (algebraMap K (TauCeti.NodeAlgebra K 0)))))
          c
        simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hsec
        rw [hsec]
        have happ : (χ ≫ Spec.algebraMap K (TauCeti.NodeAlgebra K 0)).appTop =
            (g ≫ ρ).appTop := by rw [hbase]
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
        have happ' := RingHom.congr_fun (congrArg CommRingCat.Hom.hom happ)
          ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv) c)
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at happ'
        exact happ'
    }
  -- test formally etale / ess finite type for psi
  have hψ_formal : letI := ψ.toRingHom.toAlgebra;
      Algebra.FormallyEtale (↑(X.presheaf.stalk (g y)))
      (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) := by
    letI := ψ.toRingHom.toAlgebra
    haveI : Algebra.FormallySmooth (↑(X.presheaf.stalk (g y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
      Scheme.Hom.formallySmooth_stalkMap g y
    haveI : Algebra.FormallyUnramified (↑(X.presheaf.stalk (g y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
      FormallyUnramified.stalkMap g y
    exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  have hψ_ess : letI := ψ.toRingHom.toAlgebra;
      Algebra.EssFiniteType (↑(X.presheaf.stalk (g y)))
      (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) := by
    letI := ψ.toRingHom.toAlgebra
    have h := Scheme.Hom.essFiniteType_stalkMap_toAlgebra g y
    exact h
  -- formally etale and ess finite type for phi, via composition L -> N -> T
  have hφ_formal : letI := φ.toRingHom.toAlgebra;
      Algebra.FormallyEtale (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) := by
    letI := (sIso.inv.hom).toAlgebra
    letI := (χ.stalkMap y).hom.toAlgebra
    letI := φ.toRingHom.toAlgebra
    haveI : IsScalarTower (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.FormallyEtale (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y))) := by
      let e : Localization.AtPrime (χ y).asIdeal ≃ₐ[Localization.AtPrime (χ y).asIdeal]
          (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y))) :=
        AlgEquiv.ofRingEquiv (e := sIso.symm.commRingCatIsoToRingEquiv) (fun _ => rfl)
      exact Algebra.FormallyEtale.of_equiv e
    haveI : Algebra.FormallyEtale
        (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) := by
      haveI : Algebra.FormallySmooth
          (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
          (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
        Scheme.Hom.formallySmooth_stalkMap χ y
      haveI : Algebra.FormallyUnramified
          (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
          (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
        FormallyUnramified.stalkMap χ y
      exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
    exact Algebra.FormallyEtale.comp (Localization.AtPrime (χ y).asIdeal)
      (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
      (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y))
  have hφ_ess : letI := φ.toRingHom.toAlgebra;
      Algebra.EssFiniteType (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) := by
    letI := (sIso.inv.hom).toAlgebra
    letI := (χ.stalkMap y).hom.toAlgebra
    letI := φ.toRingHom.toAlgebra
    haveI : IsScalarTower (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
      IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.EssFiniteType (Localization.AtPrime (χ y).asIdeal)
        (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y))) := by
      let e : Localization.AtPrime (χ y).asIdeal ≃ₐ[Localization.AtPrime (χ y).asIdeal]
          (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y))) :=
        AlgEquiv.ofRingEquiv (e := sIso.symm.commRingCatIsoToRingEquiv) (fun _ => rfl)
      haveI : Algebra.EssFiniteType (Localization.AtPrime (χ y).asIdeal)
          (Localization.AtPrime (χ y).asIdeal) := inferInstance
      exact Algebra.EssFiniteType.iff_of_algEquiv e |>.mp inferInstance
    haveI : Algebra.EssFiniteType
        (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
        (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
      Scheme.Hom.essFiniteType_stalkMap_toAlgebra χ y
    exact Algebra.EssFiniteType.comp (Localization.AtPrime (χ y).asIdeal)
      (↑((Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0))).presheaf.stalk (χ y)))
      (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y))
  exact ⟨hcoord0, hcoord1, hφ_local, hψ_local,
    fun c => φ.commutes c, fun c => ψ.commutes c,
    hφ_formal, hφ_ess, hψ_formal, hψ_ess⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
