module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.comodule_weight_support
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_laws
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.dual_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.FirstDisplaySurjectivity
import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtLocalToGlobal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct
open Opposite

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- If a closed immersion has the property that the composite of the character-`c` inclusion
and projection of a weight decomposition vanishes over the inverse images of affine opens of
the target, then the character-`c` summand sheaf is zero. -/
theorem characterWeightSummand_isZero_of_closedImmersion_affineOpens
    {R : Type} [CommRing R] {Z X : Scheme} (ι : Z ⟶ X) [IsClosedImmersion ι]
    (p : Z ⟶ S[R])
    [ModObj (G[R]) (Over.mk p)]
    (E : Z.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance Z p inferInstance E)
    (haq : (Over.forget (S[R])).map
        (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map
        (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) (c : ℤ)
    (h : ∀ (A : X.affineOpens) (m : Γ(E, ι ⁻¹ᵁ A.1)),
      Scheme.Modules.Hom.app (D.summand c).ι (ι ⁻¹ᵁ A.1)
        (Scheme.Modules.Hom.app (D.projection c) (ι ⁻¹ᵁ A.1) m) = 0) :
    IsZero ((D.summand c).toSheafOfModules) := by
  classical
  have hprojA : ∀ (A : X.affineOpens) (m : Γ(E, ι ⁻¹ᵁ A.1)),
      Scheme.Modules.Hom.app (D.projection c) (ι ⁻¹ᵁ A.1) m = 0 := by
    intro A m
    have hincl : Scheme.Modules.Hom.app (D.summand c).ι (ι ⁻¹ᵁ A.1) ≫
        Scheme.Modules.Hom.app (D.projection c) (ι ⁻¹ᵁ A.1) =
        𝟙 Γ((D.summand c).toSheafOfModules, ι ⁻¹ᵁ A.1) :=
      (Scheme.Modules.Hom.comp_app _ _).symm.trans
        ((congrArg (fun φ => Scheme.Modules.Hom.app φ (ι ⁻¹ᵁ A.1))
          (D.inclusion_projection c)).trans (Scheme.Modules.Hom.id_app _))
    have hid := congrArg (fun f => (ConcreteCategory.hom f)
      (Scheme.Modules.Hom.app (D.projection c) (ι ⁻¹ᵁ A.1) m)) hincl
    have hid' : Scheme.Modules.Hom.app (D.projection c) (ι ⁻¹ᵁ A.1)
        (Scheme.Modules.Hom.app (D.summand c).ι (ι ⁻¹ᵁ A.1)
          (Scheme.Modules.Hom.app (D.projection c) (ι ⁻¹ᵁ A.1) m)) =
        Scheme.Modules.Hom.app (D.projection c) (ι ⁻¹ᵁ A.1) m := by
      simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hid
    rw [← hid', h A m]
    exact map_zero _
  let F := (D.summand c).toSheafOfModules
  refine characterWeightSummand_isZero p E L haq D c ?_
  intro U _hU m
  have hst : ∀ x ∈ U, ∃ V, ∃ hV : V ≤ U, x ∈ V ∧
      F.val.map (homOfLE hV).op ((D.projection c).val.app (op U) m) =
        F.val.map (homOfLE hV).op (0 : F.val.obj (op U)) := by
    intro z hz
    have hι : Topology.IsInducing (⇑ι) :=
      (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding ι).isInducing
    obtain ⟨t, ht, hts⟩ := hι.isOpen_iff.1 U.is_open'
    let W' : X.Opens := ⟨t, ht⟩
    have hW' : ι ⁻¹ᵁ W' = U := TopologicalSpace.Opens.ext hts
    have hzW : ι z ∈ W' := by
      have hz' : z ∈ ι ⁻¹ᵁ W' := by rw [hW']; exact hz
      exact hz'
    obtain ⟨V, hVaff, hιzV, hVleW'⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show ι z ∈ W' from hzW)
    let A : X.affineOpens := ⟨V, hVaff⟩
    let VZ : Z.Opens := ι ⁻¹ᵁ A.1
    have hVZU' : ι ⁻¹ᵁ V ≤ ι ⁻¹ᵁ W' := Set.preimage_mono hVleW'
    have hVZU : VZ ≤ U := by
      simpa [VZ, hW'] using hVZU'
    have hzV : z ∈ VZ := hιzV
    refine ⟨VZ, hVZU, hzV, ?_⟩
    rw [map_zero]
    have hnat := ConcreteCategory.congr_hom
      ((D.projection c).val.naturality (homOfLE hVZU).op) m
    exact hnat.symm.trans (hprojA A _)
  exact TopCat.Presheaf.IsSheaf.section_ext (SheafOfModules.isSheaf F) hst

-- The conormal sheaf of an equivariant closed immersion with finite locally free conormal
-- sheaf carries a coherent linearization with the equivariant conormal pullback isomorphism.
section conormal_linearization
open scoped MonObj
set_option backward.isDefEq.respectTransparency false in
/-- The unit law for the isomorphism of the conormal linearization, for any names of the
schemes, the maps and the conormal sheaf. -/
theorem equivariantConormalPullbackIso_unit_of_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    {X X' : Scheme.{u}} (hX : X = Z.left) (hX' : X' = (G ⊗ Z).left)
    {a q : X' ⟶ X} (ha : a ≍ (ModObj.smul (M := G) (X := Z)).left) (hq : q ≍ (snd G Z).left)
    (E : X.Modules) (hE : E ≍ (Scheme.Hom.conormal i.left).obj)
    (Ψ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hΨ : Ψ ≍ equivariantConormalPullbackIso (G := G) i)
    {u : X ⟶ X'} (hu : u ≍ ((λ_ Z).inv ≫ η[G] ▷ Z).left) (hua : u ≫ a = 𝟙 X)
    (huq : u ≫ q = 𝟙 X) :
    (Scheme.Modules.pullbackId X).inv.app E ≫ (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
      (Scheme.Modules.pullbackComp u a).inv.app E ≫ (Scheme.Modules.pullback u).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp u q).hom.app E ≫
      (Scheme.Modules.pullbackCongr huq).hom.app E ≫
      (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E := by
  subst hX hX'
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hΨ
  exact equivariantConormalPullbackIso_unit (G := G) i

set_option backward.isDefEq.respectTransparency false in
/-- The cocycle law for the isomorphism of the conormal linearization, for any names of the
schemes, the maps and the conormal sheaf, for any proofs of the equalities of maps. -/
theorem equivariantConormalPullbackIso_cocycle_of_heq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    {X X' : Scheme.{u}} (hX : X = Z.left) (hX' : X' = (G ⊗ Z).left)
    {a q : X' ⟶ X} (ha : a ≍ (ModObj.smul (M := G) (X := Z)).left) (hq : q ≍ (snd G Z).left)
    (E : X.Modules) (hE : E ≍ (Scheme.Hom.conormal i.left).obj)
    (Ψ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E)
    (hΨ : Ψ ≍ equivariantConormalPullbackIso (G := G) i)
    {X'' : Scheme.{u}} (hX'' : X'' = ((G ⊗ G) ⊗ Z).left) {m b r : X'' ⟶ X'}
    (hm : m ≍ (μ[G] ▷ Z).left)
    (hb : b ≍ ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left)
    (hr : r ≍ ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q) :
    (Scheme.Modules.pullbackComp m a).inv.app E ≫ (Scheme.Modules.pullback m).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp m q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hmq).hom.app E =
    (Scheme.Modules.pullbackCongr hma).hom.app E ≫
      (Scheme.Modules.pullbackComp b a).inv.app E ≫
      (Scheme.Modules.pullback b).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp b q).hom.app E ≫
      (Scheme.Modules.pullbackCongr hbq).hom.app E ≫
      (Scheme.Modules.pullbackComp r a).inv.app E ≫
      (Scheme.Modules.pullback r).map Ψ.hom ≫
      (Scheme.Modules.pullbackComp r q).hom.app E := by
  subst hX hX' hX''
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hΨ
  exact equivariantConormalPullbackIso_cocycle_aux (G := G) i hmq hbq hma

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism equal to the equivariant conormal pullback isomorphism is the isomorphism
of a coherent linearization. -/
private theorem exists_conormalLinearization_of_eq {S : Scheme.{0}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Scheme.{0}} {pZ : Z ⟶ S} {pW : W ⟶ S} [IsLocallyNoetherian Z]
    [ModObj G (Over.mk pZ)] [ModObj G (Over.mk pW)] (i : Over.mk pZ ⟶ Over.mk pW)
    [IsClosedImmersion i.left] [IsModHom G i] :
    let C := (Scheme.Hom.conormal i.left).obj
    ∀ (hCoh : SheafOfModules.IsCoherent C)
      (Ψ : (Scheme.Modules.pullback ((Over.forget S).map
          (ModObj.smul (M := G) (X := Over.mk pZ)))).obj C ≅
        (Scheme.Modules.pullback ((Over.forget S).map (snd G (Over.mk pZ)))).obj C),
      Ψ = equivariantConormalPullbackIso (G := G) i →
      ∃ L : CoherentLinearizationGeneral (G := G) pZ C, L.pullbackIso = Ψ := by
  intro C hCoh Ψ hΨ
  refine ⟨⟨Ψ, hCoh, ?_, ?_⟩, rfl⟩
  · intro a q u hua huq
    have k := equivariantConormalPullbackIso_unit_of_heq (G := G) i
      (X := Z) (X' := (Over.forget S).obj (G ⊗ Over.mk pZ))
      (hX := rfl) (hX' := rfl) (a := a) (q := q) (ha := HEq.rfl) (hq := HEq.rfl)
      (E := C) (hE := HEq.rfl)
      (Ψ := Ψ) (hΨ := heq_of_eq hΨ)
      (u := u) (hu := HEq.rfl) (hua := hua) (huq := huq)
    with_reducible exact k
  · intro a q m b r hma hbq hmq
    have k := equivariantConormalPullbackIso_cocycle_of_heq (G := G) i
      (X := (Over.forget S).obj (Over.mk pZ)) (X' := (Over.forget S).obj (G ⊗ Over.mk pZ))
      (hX := rfl) (hX' := rfl) (a := a) (q := q) (ha := HEq.rfl) (hq := HEq.rfl)
      (E := C) (hE := HEq.rfl)
      (Ψ := Ψ) (hΨ := heq_of_eq hΨ)
      (X'' := (Over.forget S).obj ((G ⊗ G) ⊗ Over.mk pZ)) (hX'' := rfl)
      (m := m) (b := b) (r := r) (hm := HEq.rfl) (hb := HEq.rfl) (hr := HEq.rfl)
      hma hbq hmq
    with_reducible exact k

/-- The conormal sheaf of an equivariant closed immersion with finite locally free conormal
sheaf carries a coherent linearization with the equivariant conormal pullback isomorphism. -/
theorem equivariantConormalLinearization_exists
    {S : Scheme.{0}} {G : Over S} [GrpObj G] [Flat G.hom]
    {Z W : Scheme.{0}} {pZ : Z ⟶ S} {pW : W ⟶ S} [IsLocallyNoetherian Z]
    [ModObj G (Over.mk pZ)] [ModObj G (Over.mk pW)]
    (i : Over.mk pZ ⟶ Over.mk pW) [IsClosedImmersion i.left] [IsModHom G i]
    (hC : Scheme.Modules.isFiniteLocallyFree Z ((Scheme.Hom.conormal i.left).obj)) :
    ∃ L : CoherentLinearizationGeneral (G := G) pZ
        (Scheme.Hom.conormal i.left).obj,
      L.pullbackIso = equivariantConormalPullbackIso (G := G) i := by
  let C := (Scheme.Hom.conormal i.left).obj
  have hCoh : SheafOfModules.IsCoherent C := by
    letI : C.IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree C hC
    let F : SheafOfModules Z.ringCatSheaf := C
    haveI : F.IsLocallyFree := hC.1
    haveI : F.IsFinitePresentation := hC.2
    haveI : F.IsFiniteType := inferInstance
    exact qc_finite_type_is_coherent_module (X := Z) C
  exact exists_conormalLinearization_of_eq (G := G) i hCoh _ rfl

end conormal_linearization

/-- Additivity of precomposition on internal Hom at the monoidal unit. -/
theorem pre_add_app_unit {X : Scheme.{0}} {M N : X.Modules} (f g : M ⟶ N) :
    (MonoidalClosed.pre (f + g)).app (𝟙_ X.Modules) =
      (MonoidalClosed.pre f).app (𝟙_ X.Modules) +
        (MonoidalClosed.pre g).app (𝟙_ X.Modules) := by
  classical
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  let O : X.Modules := 𝟙_ X.Modules
  apply (SheafOfModules.ihomObjEquiv M O U).injective
  let s_f : ((ihom M).obj O).val.obj (op U) :=
    ((MonoidalClosed.pre f).app O).val.app (op U) s
  let s_g : ((ihom M).obj O).val.obj (op U) :=
    ((MonoidalClosed.pre g).app O).val.app (op U) s
  have hL : M.ihomObjEquiv O U
        (((MonoidalClosed.pre (f + g)).app O).val.app (op U) s) =
      (f + g).over U ≫ N.ihomObjEquiv O U s :=
    SheafOfModules.ihomObjEquiv_pre_app_app (R := X.sheaf)
      (M := N) (N := O) (β := f + g) U s
  have hF : M.ihomObjEquiv O U s_f =
      f.over U ≫ N.ihomObjEquiv O U s :=
    SheafOfModules.ihomObjEquiv_pre_app_app (R := X.sheaf)
      (M := N) (N := O) (β := f) U s
  have hG : M.ihomObjEquiv O U s_g =
      g.over U ≫ N.ihomObjEquiv O U s :=
    SheafOfModules.ihomObjEquiv_pre_app_app (R := X.sheaf)
      (M := N) (N := O) (β := g) U s
  have hihom_add : ∀ (a b : ((ihom M).obj O).val.obj (op U)),
      M.ihomObjEquiv O U (a + b) =
        M.ihomObjEquiv O U a + M.ihomObjEquiv O U b := by
    intro a b
    apply Stacks.AlgebraicGeometry.IdealPowerColimit.over_hom_ext
    intro V hVU m
    exact SheafOfModules.ihomObjEquiv_add_app (R := X.sheaf)
      (M := M) (N := O) U a b (V := V) (g := homOfLE hVU) (m := m)
  have hsum : ((((MonoidalClosed.pre f).app O) +
      ((MonoidalClosed.pre g).app O)).val.app (op U)) s = s_f + s_g := by
    change (Scheme.Modules.Hom.app
      (((MonoidalClosed.pre f).app O) + ((MonoidalClosed.pre g).app O)) U) s = s_f + s_g
    rw [Scheme.Modules.Hom.add_app]
    rfl
  change M.ihomObjEquiv O U
      ((((MonoidalClosed.pre (f + g)).app O).val.app (op U)) s) =
    M.ihomObjEquiv O U
      (((((MonoidalClosed.pre f).app O) +
        ((MonoidalClosed.pre g).app O)).val.app (op U)) s)
  rw [hL, hsum, hihom_add s_f s_g, hF, hG]
  have hover : (f + g).over U = f.over U + g.over U := by
    change (SheafOfModules.overFunctor X.ringCatSheaf U).map (f + g) =
      (SheafOfModules.overFunctor X.ringCatSheaf U).map f +
        (SheafOfModules.overFunctor X.ringCatSheaf U).map g
    exact (Functor.map_add (F := SheafOfModules.overFunctor X.ringCatSheaf U))
  rw [hover, Preadditive.add_comp]

/-- Pullback morphisms into a sheaf are equal if they agree on pullbacks of sections over
affine opens. -/
theorem pullback_hom_ext_of_affineOpens
    {Y X : Scheme.{0}} (q : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    {φ ψ : (Scheme.Modules.pullback q).obj M ⟶ N}
    (h : ∀ (U : X.Opens), IsAffineOpen U → ∀ s : Γ(M, U),
      φ.app (q ⁻¹ᵁ U) (q.pullbackSections M U s) =
        ψ.app (q ⁻¹ᵁ U) (q.pullbackSections M U s)) :
    φ = ψ :=
  Scheme.Modules.pullback_hom_ext_of_isAffineOpen h

/-- The linearization transport sends the pullback of a summand section to the product with
the corresponding character function. -/
theorem linearization_pullbackSections_summand_incl_apply
    {R : Type} [CommRing R] {X : Scheme}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map
        (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (b : ℤ) (U : X.Opens) (hU : IsAffineOpen U)
    (t : ((D.summand b).toSheafOfModules).val.obj (Opposite.op U)) :
    L.pullbackIso.hom.app (((Over.forget (S[R])).map
        (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackCongr haq).inv.app E).app
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)))
      = (((G[R] ⊗ Over.mk p).left).presheaf.map
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U).leTop.op
            ((show ((G[R] ⊗ Over.mk p).left ⟶ (G[R]).left) from
                (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
              ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                  (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
                (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv
                  (MonoidAlgebra.single (χ b) (1 : R))))) •
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)) := by
  obtain ⟨ρ, κ, hκ1, hκ2, hκ3, -⟩ := D.on_affines
  letI : X.Over (S[R]) := ⟨p⟩
  letI : Module R Γ(E, U) :=
    letI : Module Γ(X, U) (E.val.obj (Opposite.op U)) :=
      (E.val.obj (Opposite.op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (Opposite.op U)).hom
  letI : Module R ((fun U : {U : X.Opens // IsAffineOpen U} =>
      E.val.obj (Opposite.op U.1)) ⟨U, hU⟩) :=
    letI : Module Γ(X, U) (E.val.obj (Opposite.op U)) :=
      (E.val.obj (Opposite.op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (Opposite.op U)).hom
  haveI : TauCeti.Comodule R (H[R]) Γ(E, U) := ρ ⟨U, hU⟩
  have hs_mem : Scheme.Modules.Hom.app (D.summand b).ι U t ∈
      TauCeti.DiagonalizableGroup.weightSpace
        ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (Opposite.op U.1)) ⟨U, hU⟩)
        (CoalgHom.id R (H[R])) (χ b) := by
    have hmem : Scheme.Modules.Hom.app (D.summand b).ι U t ∈
        Set.range (Scheme.Modules.Hom.app (D.summand b).ι U) := ⟨t, rfl⟩
    rw [hκ3 b ⟨U, hU⟩] at hmem
    exact hmem
  have hcoact : (ρ ⟨U, hU⟩).coact (Scheme.Modules.Hom.app (D.summand b).ι U t) =
      Scheme.Modules.Hom.app (D.summand b).ι U t ⊗ₜ[R]
        (MonoidAlgebra.single (χ b) (1 : R) : H[R]) := by
    have h := (@TauCeti.DiagonalizableGroup.mem_weightSpace R _ (H[R]) _ _ _ _
      ((fun U : {U : X.Opens // IsAffineOpen U} => E.val.obj (Opposite.op U.1)) ⟨U, hU⟩)
      _ _ _ (CoalgHom.id R (H[R])) (χ b)
      (Scheme.Modules.Hom.app (D.summand b).ι U t)).mp hs_mem
    simp at h
    exact h
  have step1 : L.pullbackIso.hom.app (((Over.forget (S[R])).map
      (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackCongr haq).inv.app E).app
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U)
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)))
      = κ ⟨U, hU⟩ ((ρ ⟨U, hU⟩).coact (Scheme.Modules.Hom.app (D.summand b).ι U t)) :=
    (hκ2 ⟨U, hU⟩ _).symm
  have step2 : κ ⟨U, hU⟩ ((ρ ⟨U, hU⟩).coact (Scheme.Modules.Hom.app (D.summand b).ι U t)) =
      κ ⟨U, hU⟩ (Scheme.Modules.Hom.app (D.summand b).ι U t ⊗ₜ[R]
        (MonoidAlgebra.single (χ b) (1 : R) : H[R])) :=
    congrArg (κ ⟨U, hU⟩) hcoact
  have step3 : κ ⟨U, hU⟩ (Scheme.Modules.Hom.app (D.summand b).ι U t ⊗ₜ[R]
        (MonoidAlgebra.single (χ b) (1 : R) : H[R])) =
      (((G[R] ⊗ Over.mk p).left).presheaf.map
            (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ U).leTop.op
            ((show ((G[R] ⊗ Over.mk p).left ⟶ (G[R]).left) from
                (Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
              ((TauCeti.DiagonalizableGroup.groupScheme_X_left R
                  (TauCeti.SplitTorus.characterGroup (Fin 1))).symm ▸
                (Scheme.ΓSpecIso (CommRingCat.of (H[R]))).inv
                  (MonoidAlgebra.single (χ b) (1 : R))))) •
          (((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))).pullbackSections E U
            (Scheme.Modules.Hom.app (D.summand b).ι U t)) :=
    hκ1 ⟨U, hU⟩ _ _
  exact step1.trans (step2.trans step3)

end HodgeAtoms
