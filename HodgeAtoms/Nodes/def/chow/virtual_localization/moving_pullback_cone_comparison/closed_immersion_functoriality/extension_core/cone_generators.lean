module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.adjoint_difference
public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}
open PresheafCotangent PresheafPolynomial
open AlgebraicTopology CochainComplex CochainComplex.mappingCone

/-- Evaluation of the shifted inclusion commutes with the induced map on opcycles. -/
theorem coneSpecialization_inlValue {X Y K Z : CochainComplex (SheafOfModules.{w} (ringCatSheaf C)) ℤ}
    (d : X ⟶ Y) (v : K ⟶ Z) (x : X ⟶ K) (y : Y ⟶ Z) (sq : d ≫ y = x ≫ v)
    (V : D) (t : (X.X 0).val.obj (op V)) (u : (K.X 0).val.obj (op V))
    (h : (x.f 0).val.app (op V) t = u) :
    (HomologicalComplex.opcyclesMap (mappingCone.map d v x y sq) (-1)).val.app (op V)
      (((inl d).v 0 (-1) rfl ≫ (mappingCone d).pOpcycles (-1)).val.app (op V) t) =
      ((inl v).v 0 (-1) rfl ≫ (mappingCone v).pOpcycles (-1)).val.app (op V) u := by
  subst u
  have ho : ((inl d).v 0 (-1) rfl ≫ (mappingCone d).pOpcycles (-1)) ≫
      HomologicalComplex.opcyclesMap (mappingCone.map d v x y sq) (-1) =
      x.f 0 ≫ (inl v).v 0 (-1) rfl ≫ (mappingCone v).pOpcycles (-1) := by
    rw [Category.assoc, HomologicalComplex.p_opcyclesMap, ← Category.assoc,
      mappingCone.inl_v_map_f, Category.assoc]
  exact congrArg (fun f => f.val.app (op V) t) ho

/-- Naturality of the extension of scalars unit evaluated on a section. -/
theorem coneSpecialization_unitValue (b : B ⟶ C)
    {M N : SheafOfModules.{w} (ringCatSheaf B)} (x : M ⟶ N) (V : D)
    (t : M.val.obj (op V)) (u : N.val.obj (op V)) (h : x.val.app (op V) t = u) :
    let g := ringedToposMorphismOfRingMap b
    let adj := modulePullbackDirectImageAdjunction B C g
    ((modulePullback B C g).map x).val.app (op V) ((adj.unit.app M).val.app (op V) t) =
      (adj.unit.app N).val.app (op V) u := by
  intro g adj
  subst u
  refine (moduleDirectImage_map_app g ((modulePullback B C g).map x) (op V)
    ((adj.unit.app M).val.app (op V) t)).symm.trans ?_
  exact congrArg (fun u => u.val.app (op V) t) (adj.unit.naturality x).symm

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to compare maps from relative homology on polynomial relations. -/
theorem coneSpecialization_conormalExt (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]
    (hs : Sheaf.IsLocallySurjective b) {M : SheafOfModules.{w} (ringCatSheaf C)} :
    let L := cotangentCochainComplexOfSheafMap b
    ∀ f g : L.homology (-1) ⟶ M,
    (∀ (V : D) (s : B.obj.obj (op V)) (z : (L.homology (-1)).val.obj (op V)),
      b.hom.app (op V) s = 0 →
      (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) =
        (L.homologyι (-1)).val.app (op V) z →
      f.val.app (op V) z = g.val.app (op V) z) → f = g := by
  intro L f g h
  obtain ⟨_, he⟩ := cotangentConormalTruncation_of_surj b hs
  obtain ⟨k, hk⟩ := exists_normalizedKernelHomology b he
  apply conormalKernelGenerators_ext b k f g
  intro V s
  exact h V _ _ (hk V s).1 (hk V s).2

set_option backward.isDefEq.respectTransparency false in
/-- A square preserving the degree-zero variables after extension of scalars
induces an epimorphism of cones on degree minus one homology. -/
theorem coneSpecialization_coneGenerators (a : A ⟶ B) (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]
    (hs : Sheaf.IsLocallySurjective b) :
    let g := ringedToposMorphismOfRingMap b
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
    let F := (modulePullback B C g).mapHomologicalComplex (ComplexShape.up ℤ)
    let d := ringedCotangentCompositionChainMap a b
    let v := ringedCotangentCompositionChainMap (𝟙 B) b
    let gen := fun {P : Sheaf J CommRingCat.{w}} (c : P ⟶ B) (V : D) (s : B.obj.obj (op V)) =>
      let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap c)
      let e := K.extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
      e.inv.val.app (op V) (cotangentSheafGenerator c 0 V (MvPolynomial.X s))
    ∀ (x : cotangentCochainComplexOfSheafMap a ⟶ cotangentCochainComplexOfSheafMap (𝟙 B))
      (y : cotangentCochainComplexOfSheafMap (a ≫ b) ⟶ cotangentCochainComplexOfSheafMap (𝟙 B ≫ b))
      (sq : d ≫ y = F.map x ≫ v),
      (∀ V s, (x.f 0).val.app (op V) (gen a V s) = gen (𝟙 B) V s) →
      Epi (HomologicalComplex.homologyMap
        (mappingCone.map (-d) (-v) (F.map x) y (by simp [sq])) (-1)) := by
  intro g
  let := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  intro F d v gen x y sq hx
  let m := mappingCone.map (-d) (-v) (F.map x) y (by simp [sq])
  obtain ⟨k,hk⟩ := exists_ringMapConeHomology a b
  obtain ⟨l,hl⟩ := exists_ringMapConeHomology (𝟙 B) b
  have eq : (k (-1)).hom ≫ HomologicalComplex.homologyMap m (-1) = (l (-1)).hom := by
    apply (cancel_mono ((mappingCone (-v)).homologyι (-1))).mp
    rw [Category.assoc, HomologicalComplex.homologyι_naturality, ← Category.assoc]
    apply coneSpecialization_conormalExt b hs
    intro V s z h hz
    let o := HomologicalComplex.opcyclesMap m (-1)
    refine (congrArg (o.val.app (op V)) (hk V s z h hz)).trans (Eq.trans ?_ (hl V s z h hz).symm)
    refine coneSpecialization_inlValue (-d) (-v) (F.map x) y (by simp [sq]) V _ _ ?_
    let diff := fun {P : Sheaf J CommRingCat.{w}} (c : P ⟶ B) =>
      let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap c)
      let e := K.extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
      e.inv.val.app (op V) (cotangentSheafGenerator c 0 V (MvPolynomial.X s) -
        cotangentSheafGenerator c 0 V (MvPolynomial.X (0 : B.obj.obj (op V))))
    have hd {P : Sheaf J CommRingCat.{w}} (c : P ⟶ B) : diff c = gen c V s - gen c V 0 :=
      map_sub _ _ _
    refine coneSpecialization_unitValue b (x.f 0) V (diff a) (diff (𝟙 B)) ?_
    rw [hd, hd, map_sub, hx, hx]
  have : Epi ((k (-1)).hom ≫ HomologicalComplex.homologyMap m (-1)) := by rw [eq]; infer_instance
  exact epi_of_epi (k (-1)).hom (HomologicalComplex.homologyMap m (-1))

end HodgeAtoms.Stack
