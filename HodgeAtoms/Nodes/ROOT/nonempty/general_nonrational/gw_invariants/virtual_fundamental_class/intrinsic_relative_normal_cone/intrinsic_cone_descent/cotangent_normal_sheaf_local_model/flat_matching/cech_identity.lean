module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
universe u v w z

set_option backward.isDefEq.respectTransparency false in
theorem relativeCechSquarePoint_identityAtlas {C : Type u} [Category.{v} C]
    {G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    (t : H ⟶ G) {b : H ⟶ H} (u₀ : b ≅ 𝟙 H)
    (I : Type) (W : LocallyDiscrete Cᵒᵖ)
    (x : (relativeCechLevel.{u,v,w,z} I (𝟙 G) t).obj W) :
    let c := (ρ_ (𝟙 G)) ≪≫ (λ_ (𝟙 G)).symm
    let e := Bicategory.whiskerRightIso u₀ t ≪≫ (λ_ t) ≪≫ (ρ_ t).symm
    Nonempty (relativeCechSquarePoint.{u,v,w,z} c e I W x ≅ x) := by
  intro c e
  rw [relativeCechSquarePoint_eq]
  let r := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp u₀ W)
  let k : (fun i : I => (b.app W).toFunctor.obj (x.snd i)) ≅ x.snd :=
    ⟨fun i => (r.app (x.snd i)).hom, fun i => (r.app (x.snd i)).inv,
      funext fun i => (r.app (x.snd i)).hom_inv_id,
      funext fun i => (r.app (x.snd i)).inv_hom_id⟩
  refine ⟨CategoricalPullback.mkIso (Iso.refl _) k ?_⟩
  funext i
  let m := (t.app W).toFunctor
  let a := r.app (x.snd i)
  change 𝟙 _ ≫ x.iso.hom i =
    (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c W)).hom.app x.fst) ≫
      x.iso.hom i ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e W)).inv.app (x.snd i))) ≫
      m.map ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp u₀ W)).hom.app (x.snd i))
  have hc : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c W)).hom.app x.fst =
      (𝟙 _ ≫ 𝟙 _ : x.fst ⟶ x.fst) := by
    simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have he : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e W)).inv.app (x.snd i) =
      (𝟙 _ ≫ 𝟙 _) ≫ m.map a.inv := by
    simp only [a, r, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  rw [hc, he]
  change 𝟙 _ ≫ x.iso.hom i =
    ((𝟙 _ ≫ 𝟙 _) ≫ x.iso.hom i ≫ ((𝟙 _ ≫ 𝟙 _) ≫ m.map a.inv)) ≫ m.map a.hom
  simp only [Category.id_comp, Category.assoc, ← m.map_comp, Iso.inv_hom_id,
    Category.comp_id]
  erw [m.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem relativeCechSquareSourceMap_identityAtlas {S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (hId : IsRepresentableWith (fun _ _ _ => True) (𝟙 S.toSchPseudofunctor))
    (a a' : SmoothAtlas S.toSchPseudofunctor) (ha : a' = a)
    (b : a'.U ⟶ a.U) (hb : b = eqToHom (congrArg SmoothAtlas.U ha))
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ 𝟙 S.toSchPseudofunctor) :
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id a.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
    let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) a.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) a.map).symm
    let idS := 𝟙 S.toSchPseudofunctor
    let c := (ρ_ idS) ≪≫ (λ_ idS).symm
    let Q := relativeCechSquareSourceMap hS hS idS idS hId hId idS idS c a a' b e
    HEq e ep → HEq Q (𝟙 (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idS a.map) (fun n => (relativeCechAlgebraicSpaceModels hS idS hId a n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS idS hId a n).1.2))) ∧ IsIso Q := by
  subst a'
  subst b
  intro u₀ ep idS c Q he
  have he' : e = ep := eq_of_heq he
  subst e
  suffices h : Q = 𝟙 _ by
    rw [h]
    exact ⟨HEq.rfl, inferInstance⟩
  obtain ⟨q, hq⟩ := relativeCechSquareSourceMap_hasPoints hS hS idS idS hId hId
    idS idS c a a (𝟙 a.U) ep
  apply NatTrans.ext
  funext n
  apply ObjectProperty.hom_ext
  ext W x
  let M := (relativeCechAlgebraicSpaceModels hS idS hId a n).1.2
  let z := (M.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
  have hx := ((relativeCechSquareHasPoints_iff.mp hq n W).1 x).some
  exact eq_of_isomorphic_model_points M W _ x
    (hx ≪≫ (relativeCechSquarePoint_identityAtlas a.map u₀ (Fin (n.unop.len + 1)) ⟨W⟩ z).some)

end HodgeAtoms.Stack
