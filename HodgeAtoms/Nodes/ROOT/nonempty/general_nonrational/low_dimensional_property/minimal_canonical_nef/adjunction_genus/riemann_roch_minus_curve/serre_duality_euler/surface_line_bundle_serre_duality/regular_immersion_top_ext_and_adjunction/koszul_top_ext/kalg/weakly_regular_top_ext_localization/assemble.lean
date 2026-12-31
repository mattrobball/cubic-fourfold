module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.unpack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.localtriv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.thetaeq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.gen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.quoteq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.targetmap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.tgtspec

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The equality package produced from the two spec packages: localized
comparisons, Ext identifications, target maps, the conormal basis, and the
clauses needed for the final descent. An abbrev, transparent on purpose, so
downstream proofs can destructure it directly. -/
abbrev weaklyRegularTopExtLocalizedFamily_thetaPackage
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (Fam Gam : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A)
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P] : Prop :=
  let S := Submonoid.powers g
  let Ag := Localization S
  let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
  let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
  let Bg := Ag ⧸ Ig
  let F := ModuleCat.localizedModuleFunctor S
  let Lg := Shrink.{u} (LocalizedModule S L)
  let Pg := Shrink.{u} (LocalizedModule S P)
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  let hle : I ≤ Ig.comap (algebraMap A Ag) := by
    have hIg : Ig = I.map (algebraMap A Ag) := by
      simp only [Ig, I, fg, Ideal.map_ofList, List.map_ofFn]
      rfl
    rw [hIg]
    exact Ideal.le_comap_map
  let qB : B →+* Bg := Ideal.quotientMap Ig (algebraMap A Ag) hle
  let cot : I.Cotangent →ₗ[A] Ig.Cotangent :=
    Ideal.mapCotangent I Ig (Algebra.ofId A Ag) hle
  ∃ (hPF : Module.IsTorsionBySet Ag Pg Ig)
    (hPG : Module.IsTorsionBySet Ag Pg Ig),
    letI : Module Bg Pg := Module.IsTorsionBySet.module hPF
    let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
    letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
    let Targetg := HBg ⊗[Ag] Lg
    letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
    let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
    letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
    let Target := HB ⊗[A] L
    ∃ (bgF : Module.Basis (Fin c) Bg Ig.Cotangent)
      (θgF θgG : Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c ≃ₗ[Ag]
          Targetg)
      (eExtF eExtG : LocalizedModule S (Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) ≃ₗ[Ag]
        Abelian.Ext (F.obj (ModuleCat.of A P)) (F.obj (ModuleCat.of A L)) c)
      (tmF tmG : Target →ₗ[A] Targetg)
      (hTargetF : IsLocalizedModule S tmF) (hTargetG : IsLocalizedModule S tmG),
      (∀ i, bgF i = Ig.toCotangent ⟨fg i, by
        apply Ideal.subset_span
        change fg i ∈ List.ofFn fg
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩⟩) ∧
      θgF = θgG ∧ tmF = tmG ∧
      (∀ x, eExtF (LocalizedModule.mk x (1 : S)) = Abelian.Ext.mapExactFunctor F x) ∧
      (∀ x, eExtG (LocalizedModule.mk x (1 : S)) = Abelian.Ext.mapExactFunctor F x) ∧
      (letI : IsLocalizedModule S tmF := hTargetF
       let hbij : Function.Bijective (IsLocalizedModule.fromLocalizedModule S tmF) :=
         IsLocalizedModule.fromLocalizedModule.bij S tmF
       Function.Bijective (IsLocalizedModule.fromLocalizedModule S tmF) ∧
       ∀ x, IsLocalizedModule.fromLocalizedModule S tmF
           (LocalizedModule.mk ((Fam.toFun L P) x) (1 : S)) =
         θgF (eExtF (LocalizedModule.mk x (1 : S)))) ∧
      (letI : IsLocalizedModule S tmG := hTargetG
       let hbij : Function.Bijective (IsLocalizedModule.fromLocalizedModule S tmG) :=
         IsLocalizedModule.fromLocalizedModule.bij S tmG
       Function.Bijective (IsLocalizedModule.fromLocalizedModule S tmG) ∧
       ∀ x, IsLocalizedModule.fromLocalizedModule S tmG
           (LocalizedModule.mk ((Gam.toFun L P) x) (1 : S)) =
         θgG (eExtG (LocalizedModule.mk x (1 : S)))) ∧
      (∀ (φ : P →ₗ[B] B) (ω : (⋀[B]^c I.Cotangent) →ₗ[B] B) (l : L),
        ∃ (φg : Pg →ₗ[Bg] Bg) (ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg),
          (∀ p : P, φg ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm
              (LocalizedModule.mk p (1 : S))) = qB (φ p)) ∧
          (∀ m : Fin c → I.Cotangent,
            ωg (exteriorPower.ιMulti Bg c (fun i => cot (m i))) =
              qB (ω (exteriorPower.ιMulti B c m))) ∧
          tmF ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) =
            (φg ⊗ₜ[Bg] ωg) ⊗ₜ[Ag]
              ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                (LocalizedModule.mk l (1 : S)))) ∧
      (∀ (φ : P →ₗ[B] B) (ω : (⋀[B]^c I.Cotangent) →ₗ[B] B) (l : L),
        ∃ (φg : Pg →ₗ[Bg] Bg) (ωg : (⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg),
          (∀ p : P, φg ((Shrink.linearEquiv Ag (LocalizedModule S P)).symm
              (LocalizedModule.mk p (1 : S))) = qB (φ p)) ∧
          (∀ m : Fin c → I.Cotangent,
            ωg (exteriorPower.ιMulti Bg c (fun i => cot (m i))) =
              qB (ω (exteriorPower.ιMulti B c m))) ∧
          tmG ((φ ⊗ₜ[B] ω) ⊗ₜ[A] l) =
            (φg ⊗ₜ[Bg] ωg) ⊗ₜ[Ag]
              ((Shrink.linearEquiv Ag (LocalizedModule S L)).symm
                (LocalizedModule.mk l (1 : S))))

/-- Equality step for `weaklyRegularTopExtLocalizedFamily_powKillsDiff`: from
the two unpacked spec packages, the localized comparisons agree and the
theta package is produced. Split into its own declaration so its elaboration
budget is separate from the final descent. -/
theorem weaklyRegularTopExtLocalizedFamily_assemble_eq
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (Fam Gam : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (φ : P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] A ⧸ Ideal.ofList (List.ofFn f))
    (p : P) (g : A)
    (hg : Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)) g = φ p)
    (hF : weaklyRegularTopExtLocalizedFamily_specPackage f Fam L g P)
    (hG : weaklyRegularTopExtLocalizedFamily_specPackage f Gam L g P) :
    weaklyRegularTopExtLocalizedFamily_thetaPackage f Fam Gam L g P := by
  obtain ⟨bgF, eIJF, resF, isoKF, θquotF, hPF, θgF, eExtF, targetMapF, hTargetF,
    restF⟩ := hF
  obtain ⟨bgG, eIJG, resG, isoKG, θquotG, hPG, θgG, eExtG, targetMapG, hTargetG,
    restG⟩ := hG
  have hInvLgF := restF.1
  have hbgF := restF.2.1
  have heIJF := restF.2.2.1
  have hπF := restF.2.2.2.1
  have hformF := restF.2.2.2.2.1
  have hInvF := restF.2.2.2.2.2.1
  have hpureF := restF.2.2.2.2.2.2.1
  have heExtF := restF.2.2.2.2.2.2.2.1
  have hfromF := restF.2.2.2.2.2.2.2.2.1
  have hnatF := restF.2.2.2.2.2.2.2.2.2
  have hInvLgG := restG.1
  have hbgG := restG.2.1
  have heIJG := restG.2.2.1
  have hπG := restG.2.2.2.1
  have hformG := restG.2.2.2.2.1
  have hInvG := restG.2.2.2.2.2.1
  have hpureG := restG.2.2.2.2.2.2.1
  have heExtG := restG.2.2.2.2.2.2.2.1
  have hfromG := restG.2.2.2.2.2.2.2.2.1
  have hnatG := restG.2.2.2.2.2.2.2.2.2
  letI : Module.Invertible _ _ := hInvLgF
  have hbgEq : ∀ i, bgF i = bgG i := fun i => (hbgF i).trans (hbgG i).symm
  have hquot : θquotF = θquotG :=
    weaklyRegularTopExtLocalizedFamily_quotEqOfSpec _ _ resF resG isoKF isoKG
      eIJF eIJG bgF bgG θquotF θquotG heIJF heIJG hπF hπG hbgEq hformF hformG
  obtain ⟨φgF, _, hφgFval, _, _⟩ := hpureF φ 0 0
  have hgen := weaklyRegularTopExtLocalizedFamily_localizedGeneration
    (Submonoid.powers g) (M := P)
  have hgu : IsUnit (algebraMap A (Localization (Submonoid.powers g)) g) :=
    (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers g)).mpr
      ⟨g, Submonoid.mem_powers g, dvd_refl g⟩
  have heq := (hφgFval p).trans (show _ = Ideal.Quotient.mk _ (algebraMap A _ g)
    from hg ▸ Ideal.quotientMap_mk)
  have hunit := heq.symm ▸ IsUnit.map (Ideal.Quotient.mk _) hgu
  obtain ⟨eB⟩ := weaklyRegularTopExtLocalizedFamily_localTrivialization f P g hPF
    hInvF φgF _ hunit
    (fun q => (Shrink.linearEquiv (Localization (Submonoid.powers g))
      (LocalizedModule (Submonoid.powers g) P)).symm
        (LocalizedModule.mk q (1 : Submonoid.powers g))) hgen
  letI : Module _ _ := Module.IsTorsionBySet.module hPF
  have hθg : θgF = θgG := by
    refine weaklyRegularTopExtLocalizedFamily_thetaEqOfSpecNat _ _ _ _ _ _ _ eB _ _
      hquot (fun y => hnatF eB y) (fun y => hnatG eB y) ?_
    intro x
    rfl
  have htgt : targetMapF = targetMapG :=
    weaklyRegularTopExtLocalizedFamily_targetEqOfSpec f g L P hPF targetMapF targetMapG
      (fun q => (Shrink.linearEquiv (Localization (Submonoid.powers g))
        (LocalizedModule (Submonoid.powers g) P)).symm
          (LocalizedModule.mk q (1 : Submonoid.powers g))) hgen bgF hbgF hpureF hpureG
  exact ⟨hPF, hPG, bgF, θgF, θgG, eExtF, eExtG, targetMapF, targetMapG, hTargetF,
    hTargetG, hbgF, hθg, htgt, heExtF, heExtG, hfromF, hfromG, hpureF, hpureG⟩

/-- The final descent data at `(L, g, P, x)`: a torsion assertion for the
localized module, target maps for both families at the localization with
localization instances, their equality, and the equality of their
from-localized-module images of the two families' values at `x`. An abbrev,
transparent on purpose, so downstream proofs can destructure it directly. -/
abbrev weaklyRegularTopExtLocalizedFamily_keyPackage
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (Fam Gam : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L] (g : A)
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c) : Prop :=
  let S := Submonoid.powers g
  let Ag := Localization S
  let fg : Fin c → Ag := fun i => algebraMap A Ag (f i)
  let Ig : Ideal Ag := Ideal.ofList (List.ofFn fg)
  let Bg := Ag ⧸ Ig
  let Lg := Shrink.{u} (LocalizedModule S L)
  let Pg := Shrink.{u} (LocalizedModule S P)
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let B := A ⧸ I
  ∃ (hPF : Module.IsTorsionBySet Ag Pg Ig)
    (hPG : Module.IsTorsionBySet Ag Pg Ig),
    letI : Module Bg Pg := Module.IsTorsionBySet.module hPF
    let HBg := (Pg →ₗ[Bg] Bg) ⊗[Bg] ((⋀[Bg]^c Ig.Cotangent) →ₗ[Bg] Bg)
    letI : Module Ag HBg := Module.compHom HBg (Ideal.Quotient.mk Ig)
    let Targetg := HBg ⊗[Ag] Lg
    letI : Module A Targetg := Module.compHom Targetg (algebraMap A Ag)
    let HB := (P →ₗ[B] B) ⊗[B] ((⋀[B]^c I.Cotangent) →ₗ[B] B)
    letI : Module A HB := Module.compHom HB (Ideal.Quotient.mk I)
    let Target := HB ⊗[A] L
    ∃ (tmF tmG : Target →ₗ[A] Targetg)
      (hTargetF : IsLocalizedModule S tmF) (hTargetG : IsLocalizedModule S tmG),
      tmF = tmG ∧
      (letI : IsLocalizedModule S tmF := hTargetF
       letI : IsLocalizedModule S tmG := hTargetG
       IsLocalizedModule.fromLocalizedModule S tmF
           (LocalizedModule.mk ((Fam.toFun L P) x) (1 : S)) =
         IsLocalizedModule.fromLocalizedModule S tmG
           (LocalizedModule.mk ((Gam.toFun L P) x) (1 : S))) ∧
      (letI : IsLocalizedModule S tmF := hTargetF
       Function.Bijective (IsLocalizedModule.fromLocalizedModule S tmF))

/-- Key step for `weaklyRegularTopExtLocalizedFamily_powKillsDiff`: given the
theta package, the two families' values at `x` have equal images under their
from-localized-module maps, by the equal localized comparisons. -/
theorem weaklyRegularTopExtLocalizedFamily_assemble_key
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (Fam Gam : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c)
    (g : A)
    (hEq : weaklyRegularTopExtLocalizedFamily_thetaPackage f Fam Gam L g P) :
    weaklyRegularTopExtLocalizedFamily_keyPackage f Fam Gam L g P x := by
  obtain ⟨hPF, hPG, bgF, θgF, θgG, eExtF, eExtG, tmF, tmG, hTargetF, hTargetG,
    hbgF, hθg, htgt, heExtF, heExtG, hfromF, hfromG, hpureF, hpureG⟩ := hEq
  have hmid : θgF (eExtF (LocalizedModule.mk x (1 : Submonoid.powers g))) =
      θgG (eExtG (LocalizedModule.mk x (1 : Submonoid.powers g))) := by
    rw [heExtF x, heExtG x, hθg]
  have key := (hfromF.2 x).trans (hmid.trans (hfromG.2 x).symm)
  exact ⟨hPF, hPG, tmF, tmG, hTargetF, hTargetG, htgt, key, hfromF.1⟩

/-- Descent through a localization map at powers of `g`: if two equal
localization maps send `a` and `b` to the same element (read through their
from-localized-module maps), and the first from-localized-module map is
bijective, then some power of `g` sends `a` and `b` to the same element. -/
private theorem weaklyRegularTopExtLocalizedFamily_descend
    {A : Type u} [CommRing A] (g : A) {T : Type u} {Tg : Type*}
    {_ : AddCommMonoid T} {_ : Module A T} {_ : AddCommMonoid Tg} {_ : Module A Tg}
    (tmF tmG : T →ₗ[A] Tg) (htgt : tmF = tmG)
    (hF : IsLocalizedModule (Submonoid.powers g) tmF)
    (hG : IsLocalizedModule (Submonoid.powers g) tmG) (a b : T)
    (hkey : @IsLocalizedModule.fromLocalizedModule A _ (Submonoid.powers g) T Tg _ _ _ _ tmF hF
        (LocalizedModule.mk a (1 : Submonoid.powers g)) =
      @IsLocalizedModule.fromLocalizedModule A _ (Submonoid.powers g) T Tg _ _ _ _ tmG hG
        (LocalizedModule.mk b (1 : Submonoid.powers g)))
    (hbij : Function.Bijective
      (@IsLocalizedModule.fromLocalizedModule A _ (Submonoid.powers g) T Tg _ _ _ _ tmF hF)) :
    ∃ k : ℕ, g ^ k • a = g ^ k • b := by
  subst htgt
  have h := hbij.1 hkey
  rw [LocalizedModule.mk_eq] at h
  obtain ⟨⟨u, hu⟩, h⟩ := h
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hu
  exact ⟨k, by simpa [Submonoid.smul_def] using h⟩

/-- In any module over a ring, `z + (-1) • z = 0`. -/
private theorem weaklyRegularTopExtLocalizedFamily_add_neg_one_smul
    {A : Type u} [CommRing A] {T : Type*} [AddCommMonoid T] [Module A T] (z : T) :
    z + (-1 : A) • z = 0 := by
  calc z + (-1 : A) • z = (1 + -1 : A) • z := by rw [add_smul, one_smul]
    _ = 0 := by rw [add_neg_cancel, zero_smul]

/-- Final assembly for `weaklyRegularTopExtLocalizedFamily_powKillsDiff`:
given the key package, the target maps are equal; substituting that equality
and descending through localization (`LocalizedModule.mk_eq`) gives a power of `g`
killing the difference of the two families' values. -/
theorem weaklyRegularTopExtLocalizedFamily_assemble
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (Fam Gam : KoszulTopExtFamily f)
    (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
    (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P]
    (x : Abelian.Ext (ModuleCat.of A P) (ModuleCat.of A L) c)
    (g : A)
    (hEq : weaklyRegularTopExtLocalizedFamily_keyPackage f Fam Gam L g P x) :
    ∃ k : ℕ, g ^ k • (Fam.toFun L P x + (-1 : A) • Gam.toFun L P x) = 0 := by
  obtain ⟨_hPF, _hPG, tmF, tmG, hTargetF, hTargetG, htgt, hkey, hbij⟩ := hEq
  obtain ⟨k, hk⟩ := weaklyRegularTopExtLocalizedFamily_descend g tmF tmG htgt hTargetF
    hTargetG _ _ hkey hbij
  refine ⟨k, ?_⟩
  letI : Module A ((P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)] A ⧸ Ideal.ofList (List.ofFn f)) ⊗[A ⧸
      Ideal.ofList (List.ofFn f)] ((⋀[A ⧸ Ideal.ofList (List.ofFn f)]^c
        (Ideal.ofList (List.ofFn f)).Cotangent) →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
          A ⧸ Ideal.ofList (List.ofFn f))) :=
    Module.compHom _ (Ideal.Quotient.mk (Ideal.ofList (List.ofFn f)))
  rw [smul_add, smul_comm (g ^ k) (-1 : A), hk]
  exact weaklyRegularTopExtLocalizedFamily_add_neg_one_smul _

end HodgeAtoms
